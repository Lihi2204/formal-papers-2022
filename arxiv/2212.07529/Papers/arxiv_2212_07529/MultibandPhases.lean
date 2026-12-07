module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph E. Avron, Ari M. Turner, "Homotopy
   of periodic two by two matrices", arXiv:2212.07529 (v3), https://arxiv.org/abs/2212.07529.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_07529.SymmetryReduction
public import Papers.arxiv_2212_07529.HomotopyReduction
public import PaperLib.AlgebraicTopology.Homotopy.SimpleSpace.FreeHomotopy
public import PaperLib.Topology.Circle.MapDegree
public import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
public import TauCeti.AlgebraicTopology.UniversalCover.RealProjective.Basic
public import TauCeti.AlgebraicTopology.UniversalCover.RealProjective.Circle
public import TauCeti.AlgebraicTopology.UniversalCover.RealProjective.FundamentalGroup.Basic
public import TauCeti.Topology.Covering.Convex

/-!
# Fragile Multiband Topological Phases

This module formalizes Section 6.1 (`\label{sec:fragile}` — Fragile phases) of Section 6 of
Avron and Turner's *Homotopy of periodic two by two matrices*
(`arXiv:2212.07529v3`):

- **Real rank-1 projections and `B ∘ (σ_x ∘ *)` reality** (`\ref{e:sa}`):
  Real `n × n` rank-1 projections `RealRankOneProj n`, their homeomorphism with complex
  real-entry Hermitian rank-1 projections `RealHermRankOneProj n`, and the `n = 2` reduction
  of `B ∘ (σ_x ∘ *)` invariance to entrywise reality `H^*(z) = H(z)`.
- **Projective identification**:
  Homeomorphism `RealRankOneProj (m + 1) ≃ₜ TauCeti.RealProjectiveSpace m` (`|v⟩⟨v|` modulo
  `±1`), specializing at `m = 1` to `RealRankOneProj 2 ≃ₜ Circle`.
- **Periodic eigenvector lift and monodromy parity**:
  Existence of continuous unit eigenvector curves on `[-π, π]` (`exists_unitEigenvectorCurve`)
  with periodic/antiperiodic boundary condition `v(-π) = ±v(π)`, and free-homotopy invariance
  of the monodromy sign `realProjMonodromySign : [S¹, RP^m] → ℤˣ`.
- **`ℤ` vs `ℤˣ` homotopy classification and fragile stabilization**:
  The `ℤ` classification for `n = 2` (with explicit calculation on `cos(nk) σ_x + sin(nk) σ_z`,
  whose eigenvector rotates at half the angle), the `ℤˣ` classification for `n ≥ 3` via simple
  connectivity of `S^{n-1}`, and the stabilization map `P ↦ diag(P, 0)` collapsing `2`-band
  phases of the same parity (`ℤ ↠ ℤˣ`, witnessed by `realXZLoop 0` and `realXZLoop 2`).

## Main declarations

- `RealRankOneProj`, `RealHermRankOneProj`, `realRankOneProjHomeomorphComplex`,
  `bondThetaPlus_sigmaX_conj_iff`, `groundStateProj_map_star_of_map_star`,
  `groundStateProjRealLoop`.
- `projOfUnitVec`, `projFromRP`, `realProjectiveHomeomorphRealRankOneProj`,
  `realRankOneProjHomeomorphRealProjective`, `realRankOneProjTwoHomeomorphCircle`.
- `exists_unitEigenvectorCurve`, `loopMonodromySign`, `realProjMonodromySign`,
  `freeHomotopySetRealRankOneProjTwoEquivInt`, `realXZLoop`,
  `freeHomotopySetRealRankOneProjTwoEquivInt_realXZLoop`.
- `realProjMonodromySign_bijective`, `freeHomotopySetRealProjectiveEquivUnits`,
  `freeHomotopySetRealRankOneProjEquivUnits`.
- `stabilizeRealRankOneProj`, `realProjMonodromySign_stabilize`,
  `stabilize_freeHomotopySet_two`, `stabilize_realXZLoop_collapses_same_parity`.

## Source correspondence

- `main.tex`:
  - Section 6.1 (`main.tex:856–929`, `\ref{e:sa}`, `Fig. \ref{f:vectors}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_07529

open Matrix Complex
open scoped ComplexConjugate EuclideanSpace

/-! ### Section 6.1: Real rank-1 projections and `RealProjectiveSpace` homeomorphism -/

/-- A real `n × n` symmetric rank-1 orthogonal projection (`Pᵀ = P`, `P² = P`, `Tr P = 1`). -/
@[ext]
structure RealRankOneProj (n : ℕ) : Type where
  /-- The underlying `n × n` real matrix. -/
  mat : Matrix (Fin n) (Fin n) ℝ
  /-- Symmetry / Hermiticity `Pᵀ = P`. -/
  isHermitian : mat.IsHermitian
  /-- Idempotence `P² = P`. -/
  mul_self : mat * mat = mat
  /-- Unit trace `Tr P = 1`. -/
  trace_eq_one : mat.trace = 1

noncomputable instance instTopologicalSpaceRealRankOneProj (n : ℕ) :
    TopologicalSpace (RealRankOneProj n) :=
  TopologicalSpace.induced RealRankOneProj.mat inferInstance

lemma isEmbedding_realRankOneProj_mat (n : ℕ) :
    Topology.IsEmbedding (RealRankOneProj.mat (n := n)) :=
  ⟨⟨rfl⟩, fun _ _ h ↦ RealRankOneProj.ext h⟩

instance instT2SpaceRealRankOneProj (n : ℕ) : T2Space (RealRankOneProj n) :=
  (isEmbedding_realRankOneProj_mat n).t2Space

/-- Complex `n × n` real-entry Hermitian rank-1 projections
`{P : Matrix (Fin n) (Fin n) ℂ // Pᴴ = P ∧ P^* = P ∧ P² = P ∧ Tr P = 1}` (`\ref{e:sa}`). -/
abbrev RealHermRankOneProj (n : ℕ) : Type :=
  {P : Matrix (Fin n) (Fin n) ℂ //
    P.IsHermitian ∧ P.map star = P ∧ P * P = P ∧ P.trace = 1}

private lemma eq_map_ofReal_re_of_map_star {n : ℕ} {P : Matrix (Fin n) (Fin n) ℂ}
    (hstar : P.map star = P) : (P.map Complex.re).map Complex.ofReal = P := by
  ext i j
  have hij : star (P i j) = P i j := congrFun₂ hstar i j
  have him : (P i j).im = 0 := by
    have := congrArg Complex.im hij
    simp only [Complex.star_def, Complex.conj_im] at this
    linarith
  exact Complex.ext rfl him.symm

/-- Homeomorphism identifying real `n × n` rank-1 orthogonal projections with real-entry complex
Hermitian rank-1 projections (`main.tex:866`). -/
noncomputable def realRankOneProjHomeomorphComplex (n : ℕ) :
    RealRankOneProj n ≃ₜ RealHermRankOneProj n where
  toFun P := ⟨P.mat.map Complex.ofReal, by
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext i j
      have hij : P.mat j i = P.mat i j := by
        simpa [conjTranspose_apply] using congrFun₂ P.isHermitian i j
      simp [conjTranspose_apply, hij]
    · ext i j; simp
    · ext i j
      have hij := congrFun₂ P.mul_self i j
      simp only [Matrix.mul_apply, Matrix.map_apply] at hij ⊢
      exact_mod_cast hij
    · have htr := P.trace_eq_one
      simp only [Matrix.trace, Matrix.diag, Matrix.map_apply] at htr ⊢
      exact_mod_cast htr⟩
  invFun Q :=
    { mat := Q.1.map Complex.re
      isHermitian := by
        ext i j
        have hij := congrArg Complex.re (congrFun₂ Q.2.1 i j)
        simpa [conjTranspose_apply] using hij
      mul_self := by
        have hmul : (Q.1.map Complex.re * Q.1.map Complex.re).map Complex.ofReal =
            (Q.1.map Complex.re).map Complex.ofReal := by
          have h1 : (Q.1.map Complex.re * Q.1.map Complex.re).map Complex.ofReal =
              (Q.1.map Complex.re).map Complex.ofReal *
                (Q.1.map Complex.re).map Complex.ofReal := by
            ext i j
            simp [Matrix.mul_apply]
          rw [h1, eq_map_ofReal_re_of_map_star Q.2.2.1, Q.2.2.2.1]
        ext i j
        exact Complex.ofReal_injective (congrFun₂ hmul i j)
      trace_eq_one := by
        have htr : ((Q.1.map Complex.re).trace : ℂ) = 1 := by
          have hq : ((Q.1.map Complex.re).map Complex.ofReal).trace = 1 := by
            rw [eq_map_ofReal_re_of_map_star Q.2.2.1, Q.2.2.2.2]
          simpa [Matrix.trace, Matrix.diag] using hq
        exact Complex.ofReal_injective htr }
  left_inv P := by
    apply RealRankOneProj.ext
    ext i j
    simp
  right_inv Q := Subtype.ext (eq_map_ofReal_re_of_map_star Q.2.2.1)
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_matrix fun i j ↦ Complex.continuous_ofReal.comp ?_
    exact (continuous_apply j).comp
      ((continuous_apply i).comp (isEmbedding_realRankOneProj_mat n).continuous)
  continuous_invFun := by
    rw [(isEmbedding_realRankOneProj_mat n).continuous_iff]
    refine continuous_matrix fun i j ↦ Complex.continuous_re.comp ?_
    exact (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)

/-- Under `B ∘ (σ_x ∘ *)`, the two-band invariance `H(z) = σ_x (σ_x H^*(z) σ_x) σ_x` reduces to
entrywise reality `H^*(z) = H(z)` (`main.tex:868`). -/
theorem bondThetaPlus_sigmaX_conj_iff (H : C(Circle, Matrix (Fin 2) (Fin 2) ℂ)) :
    (∀ z, H z = sigmaX * (sigmaX * (H z).map star * sigmaX) * sigmaX) ↔
      ∀ z, (H z).map star = H z := by
  refine forall_congr' fun z ↦ ?_
  have hconj : sigmaX * (sigmaX * (H z).map star * sigmaX) * sigmaX = (H z).map star := by
    calc sigmaX * (sigmaX * (H z).map star * sigmaX) * sigmaX
        = (sigmaX * sigmaX) * (H z).map star * (sigmaX * sigmaX) := by simp only [Matrix.mul_assoc]
      _ = (H z).map star := by rw [sigmaX_mul_sigmaX, one_mul, mul_one]
  rw [hconj, eq_comm]

/-- A real gapped `2 × 2` Hermitian matrix has `y = 0` and real ground-state projection
(`main.tex:868`). -/
theorem groundStateProj_map_star_of_map_star {A : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : IsGappedHermitian A) (hreal : A.map star = A) :
    (groundStateProj A hA).map star = groundStateProj A hA := by
  have hy0 : blochVec A 1 = 0 := by
    have h1 := congrFun (blochVec_conj A) 1
    rw [hreal] at h1
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h1
    linarith
  have huy : WithLp.ofLp (unitBlochVec A hA : EuclideanSpace ℝ (Fin 3)) 1 = 0 := by
    simp [coe_unitBlochVec, hy0]
  rw [groundStateProj_def]
  have h1 : (1 : Matrix (Fin 2) (Fin 2) ℂ).map star = 1 := by
    ext a b; fin_cases a <;> fin_cases b <;> simp
  have hp : (TauCeti.pauli (WithLp.ofLp (unitBlochVec A hA : EuclideanSpace ℝ (Fin 3)))).map star =
      TauCeti.pauli (WithLp.ofLp (unitBlochVec A hA : EuclideanSpace ℝ (Fin 3))) := by
    rw [conj_pauli]
    congr 1
    ext k
    fin_cases k
    · simp
    · change -WithLp.ofLp (unitBlochVec A hA : EuclideanSpace ℝ (Fin 3)) 1 =
        WithLp.ofLp (unitBlochVec A hA : EuclideanSpace ℝ (Fin 3)) 1
      rw [huy, neg_zero]
    · simp
  ext i j
  have hs : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by norm_num
  have h1ij : star ((1 : Matrix (Fin 2) (Fin 2) ℂ) i j) = (1 : Matrix (Fin 2) (Fin 2) ℂ) i j :=
    congrFun₂ h1 i j
  have hpij : star (TauCeti.pauli (WithLp.ofLp (unitBlochVec A hA : EuclideanSpace ℝ (Fin 3)))
      i j) = TauCeti.pauli (WithLp.ofLp (unitBlochVec A hA : EuclideanSpace ℝ (Fin 3))) i j :=
    congrFun₂ hp i j
  simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, star_mul,
    star_sub, hs, h1ij, hpij]
  ring

/-- Lift the ground-state projection of a real gapped `2 × 2` Hermitian matrix into
`RealRankOneProj 2` (`main.tex:868`). -/
noncomputable def realRankOneProjOfRealGapped {A : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : IsGappedHermitian A) (hreal : A.map star = A) : RealRankOneProj 2 :=
  (realRankOneProjHomeomorphComplex 2).symm
    ⟨groundStateProj A hA, isHermitian_groundStateProj A hA,
      groundStateProj_map_star_of_map_star hA hreal,
      groundStateProj_mul_self A hA, trace_groundStateProj A hA⟩

theorem realRankOneProjOfRealGapped_map_ofReal {A : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : IsGappedHermitian A) (hreal : A.map star = A) :
    (realRankOneProjOfRealGapped hA hreal).mat.map Complex.ofReal = groundStateProj A hA := by
  unfold realRankOneProjOfRealGapped
  exact eq_map_ofReal_re_of_map_star (groundStateProj_map_star_of_map_star hA hreal)

/-- Continuous loop of `RealRankOneProj 2` projections induced by a real gapped `2 × 2` Bloch loop.
-/
noncomputable def groundStateProjRealLoop (H : C(Circle, Matrix (Fin 2) (Fin 2) ℂ))
    (hgap : IsGappedBlochLoop H) (hreal : ∀ z, (H z).map star = H z) :
    C(Circle, RealRankOneProj 2) where
  toFun z := realRankOneProjOfRealGapped ((isGappedBlochLoop_def H).mp hgap z) (hreal z)
  continuous_toFun := by
    refine (realRankOneProjHomeomorphComplex 2).symm.continuous.comp ?_
    refine Continuous.subtype_mk ?_ _
    have hcont : Continuous fun z : Circle ↦
        WithLp.ofLp (unitBlochVec (H z) ((isGappedBlochLoop_def H).mp hgap z) :
          EuclideanSpace ℝ (Fin 3)) :=
      (PiLp.continuous_ofLp 2 _).comp (continuous_unitBlochVec H.continuous
        ((isGappedBlochLoop_def H).mp hgap))
    refine Continuous.congr ?_ (fun z ↦ (groundStateProj_def _ _).symm)
    exact Continuous.const_smul (continuous_const.sub (continuous_pauli_comp hcont)) (1 / 2 : ℂ)

private lemma dotProduct_self_of_mem_sphere {n : ℕ}
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    WithLp.ofLp (v : EuclideanSpace ℝ (Fin n)) ⬝ᵥ
      WithLp.ofLp (v : EuclideanSpace ℝ (Fin n)) = 1 := by
  have h1 : ‖(v : EuclideanSpace ℝ (Fin n))‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
  have hsq : ‖(v : EuclideanSpace ℝ (Fin n))‖ ^ 2 =
      WithLp.ofLp (v : EuclideanSpace ℝ (Fin n)) ⬝ᵥ
        WithLp.ofLp (v : EuclideanSpace ℝ (Fin n)) := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [dotProduct, Real.norm_eq_abs, sq]
  rw [h1, one_pow] at hsq
  exact hsq.symm

/-- The rank-1 orthogonal projection `|v⟩⟨v| = vecMulVec v v` associated with a unit vector
`v ∈ S^m`. -/
noncomputable def projOfUnitVec {m : ℕ}
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) : RealRankOneProj (m + 1) where
  mat := Matrix.vecMulVec (WithLp.ofLp (v : EuclideanSpace ℝ (Fin (m + 1))))
    (WithLp.ofLp (v : EuclideanSpace ℝ (Fin (m + 1))))
  isHermitian := by
    ext i j
    simp [conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
  mul_self := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply]
    calc ∑ k : Fin (m + 1), (v.1 i * v.1 k) * (v.1 k * v.1 j)
        = v.1 i * (∑ k : Fin (m + 1), v.1 k * v.1 k) * v.1 j := by
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = v.1 i * 1 * v.1 j := by
            have hd := dotProduct_self_of_mem_sphere v
            simp only [dotProduct] at hd
            rw [hd]
      _ = v.1 i * v.1 j := by ring
  trace_eq_one := by
    simpa [Matrix.trace, Matrix.vecMulVec_apply, dotProduct] using dotProduct_self_of_mem_sphere v

@[simp]
theorem projOfUnitVec_mat {m : ℕ}
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    (projOfUnitVec v).mat = Matrix.vecMulVec (WithLp.ofLp (v : EuclideanSpace ℝ (Fin (m + 1))))
      (WithLp.ofLp (v : EuclideanSpace ℝ (Fin (m + 1)))) := by
  unfold projOfUnitVec; rfl

@[simp]
theorem projOfUnitVec_neg {m : ℕ}
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    projOfUnitVec (-v) = projOfUnitVec v := by
  apply RealRankOneProj.ext
  ext i j
  simp [Matrix.vecMulVec_apply]

/-- Descent of `v ↦ |v⟩⟨v|` to `TauCeti.RealProjectiveSpace m`. -/
noncomputable def projFromRP (m : ℕ) : TauCeti.RealProjectiveSpace m → RealRankOneProj (m + 1) :=
  TauCeti.RealProjectiveSpace.lift m projOfUnitVec projOfUnitVec_neg

@[simp]
theorem projFromRP_mk (m : ℕ) (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    projFromRP m (TauCeti.RealProjectiveSpace.mk m v) = projOfUnitVec v := by
  unfold projFromRP
  exact TauCeti.RealProjectiveSpace.lift_mk m projOfUnitVec projOfUnitVec_neg v

private lemma injective_projFromRP (m : ℕ) : Function.Injective (projFromRP m) := by
  intro x y hxy
  obtain ⟨v, rfl⟩ := TauCeti.RealProjectiveSpace.mk_surjective m x
  obtain ⟨w, rfl⟩ := TauCeti.RealProjectiveSpace.mk_surjective m y
  rw [projFromRP_mk, projFromRP_mk] at hxy
  have hmat := congrArg RealRankOneProj.mat hxy
  simp only [projOfUnitVec_mat] at hmat
  set u := WithLp.ofLp (v : EuclideanSpace ℝ (Fin (m + 1)))
  set z := WithLp.ofLp (w : EuclideanSpace ℝ (Fin (m + 1)))
  have hmul := congrArg (· *ᵥ z) hmat
  have huz : Matrix.vecMulVec u u *ᵥ z = (u ⬝ᵥ z) • u := by
    ext i
    simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hzz : Matrix.vecMulVec z z *ᵥ z = z := by
    ext i
    simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct]
    calc ∑ j : Fin (m + 1), z i * z j * z j
        = z i * (∑ j : Fin (m + 1), z j * z j) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = z i * 1 := by
            have hd := dotProduct_self_of_mem_sphere w
            simp only [dotProduct] at hd
            rw [hd]
      _ = z i := mul_one _
  rw [huz, hzz] at hmul
  have hsq : (u ⬝ᵥ z) ^ 2 = 1 := by
    have hdot := congrArg (· ⬝ᵥ z) hmul
    have hd1 : ((u ⬝ᵥ z) • u) ⬝ᵥ z = (u ⬝ᵥ z) ^ 2 := by
      simp only [smul_dotProduct, smul_eq_mul, sq]
    rw [hd1, dotProduct_self_of_mem_sphere w] at hdot
    exact hdot
  rw [TauCeti.RealProjectiveSpace.mk_eq_mk_iff]
  rcases sq_eq_one_iff.mp hsq with hc | hc
  · left
    rw [hc, one_smul] at hmul
    exact Subtype.ext (WithLp.ofLp_injective 2 hmul)
  · right
    rw [hc, neg_one_smul] at hmul
    exact Subtype.ext (WithLp.ofLp_injective 2 (neg_eq_iff_eq_neg.mp hmul))

private lemma surjective_projFromRP (m : ℕ) : Function.Surjective (projFromRP m) := by
  intro P
  have hP := P.isHermitian
  have heig_idem (i : Fin (m + 1)) :
      hP.eigenvalues i * hP.eigenvalues i = hP.eigenvalues i := by
    set u := hP.eigenvectorBasis i
    have hu1 : P.mat *ᵥ ⇑u = hP.eigenvalues i • ⇑u := by
      simpa using hP.mulVec_eigenvectorBasis i
    have hu2 : P.mat *ᵥ ⇑u = (hP.eigenvalues i * hP.eigenvalues i) • ⇑u := by
      calc P.mat *ᵥ ⇑u = (P.mat * P.mat) *ᵥ ⇑u := by rw [P.mul_self]
        _ = P.mat *ᵥ (P.mat *ᵥ ⇑u) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = P.mat *ᵥ (hP.eigenvalues i • ⇑u) := by rw [hu1]
        _ = hP.eigenvalues i • (P.mat *ᵥ ⇑u) := Matrix.mulVec_smul _ _ _
        _ = (hP.eigenvalues i * hP.eigenvalues i) • ⇑u := by rw [hu1, smul_smul]
    have hnorm : ‖u‖ = 1 := hP.eigenvectorBasis.orthonormal.norm_eq_one i
    have hne : (⇑u : Fin (m + 1) → ℝ) ≠ 0 := by
      intro hz
      have : u = 0 := WithLp.ofLp_injective 2 hz
      rw [this, norm_zero] at hnorm
      linarith
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
    have hcmp := congrFun (hu2.symm.trans hu1) j
    simp only [Pi.smul_apply, smul_eq_mul] at hcmp
    exact mul_right_cancel₀ hj hcmp
  have heig_bin (i : Fin (m + 1)) : hP.eigenvalues i = 0 ∨ hP.eigenvalues i = 1 := by
    have hmul : hP.eigenvalues i * (hP.eigenvalues i - 1) = 0 := by linarith [heig_idem i]
    rcases mul_eq_zero.mp hmul with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  have heig_nonneg (i : Fin (m + 1)) : 0 ≤ hP.eigenvalues i := by
    rcases heig_bin i with h0 | h1 <;> linarith
  have hsum : ∑ i : Fin (m + 1), hP.eigenvalues i = 1 := by
    have ht := P.trace_eq_one.symm.trans hP.trace_eq_sum_eigenvalues
    simpa [RCLike.ofReal_real_eq_id] using ht.symm
  have hex : ∃ i₀ : Fin (m + 1), hP.eigenvalues i₀ = 1 := by
    by_contra hnone
    push Not at hnone
    have hall : ∀ i, hP.eigenvalues i = 0 := fun i ↦ (heig_bin i).resolve_right (hnone i)
    simp [hall] at hsum
  obtain ⟨i₀, hi₀⟩ := hex
  have huniq : ∀ i : Fin (m + 1), i ≠ i₀ → hP.eigenvalues i = 0 := by
    intro i hne
    rcases heig_bin i with h0 | h1
    · exact h0
    · exfalso
      have hge : hP.eigenvalues i₀ + hP.eigenvalues i ≤ ∑ j : Fin (m + 1), hP.eigenvalues j := by
        have hsub : ({i₀, i} : Finset (Fin (m + 1))) ⊆ Finset.univ := Finset.subset_univ _
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ heig_nonneg j
        rw [Finset.sum_pair hne.symm] at hle
        exact hle
      linarith
  let v : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 :=
    ⟨hP.eigenvectorBasis i₀, mem_sphere_zero_iff_norm.mpr
      (hP.eigenvectorBasis.orthonormal.norm_eq_one i₀)⟩
  refine ⟨TauCeti.RealProjectiveSpace.mk m v, ?_⟩
  apply RealRankOneProj.ext
  rw [projFromRP_mk, projOfUnitVec_mat]
  ext a b
  have hspec := congrFun₂ hP.spectral_theorem a b
  rw [Unitary.conjStarAlgAut_apply] at hspec
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, star_eq_conjTranspose, conjTranspose_apply,
    star_trivial, RCLike.ofReal_real_eq_id, Function.comp_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hspec
  rw [hspec, Finset.sum_eq_single i₀]
  · simp [v, hi₀, Matrix.vecMulVec_apply]
  · intro i _ hne
    simp [huniq i hne]
  · intro h
    exact absurd (Finset.mem_univ i₀) h

private lemma continuous_projFromRP (m : ℕ) : Continuous (projFromRP m) := by
  rw [(TauCeti.RealProjectiveSpace.isQuotientMap_mk m).continuous_iff,
    (isEmbedding_realRankOneProj_mat (m + 1)).continuous_iff]
  refine continuous_matrix fun i j ↦ ?_
  have hc : Continuous fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ↦
      WithLp.ofLp (v : EuclideanSpace ℝ (Fin (m + 1))) :=
    (PiLp.continuous_ofLp 2 _).comp continuous_subtype_val
  have hcongr : (fun x ↦ (RealRankOneProj.mat ∘ projFromRP m ∘
      TauCeti.RealProjectiveSpace.mk m) x i j) =
      fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ↦
        WithLp.ofLp (x : EuclideanSpace ℝ (Fin (m + 1))) i *
          WithLp.ofLp (x : EuclideanSpace ℝ (Fin (m + 1))) j := by
    ext x
    simp [projFromRP_mk, projOfUnitVec_mat, Matrix.vecMulVec_apply]
  rw [hcongr]
  exact ((continuous_apply i).comp hc).mul ((continuous_apply j).comp hc)

/-- Homeomorphism `TauCeti.RealProjectiveSpace m ≃ₜ RealRankOneProj (m + 1)` (`v ↦ |v⟩⟨v|`). -/
noncomputable def realProjectiveHomeomorphRealRankOneProj (m : ℕ) :
    TauCeti.RealProjectiveSpace m ≃ₜ RealRankOneProj (m + 1) :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (projFromRP m) ⟨injective_projFromRP m, surjective_projFromRP m⟩)
    (continuous_projFromRP m)

/-- Homeomorphism `RealRankOneProj (m + 1) ≃ₜ TauCeti.RealProjectiveSpace m` (`main.tex:870`). -/
noncomputable def realRankOneProjHomeomorphRealProjective (m : ℕ) :
    RealRankOneProj (m + 1) ≃ₜ TauCeti.RealProjectiveSpace m :=
  (realProjectiveHomeomorphRealRankOneProj m).symm

@[simp]
theorem realProjectiveHomeomorphRealRankOneProj_mk (m : ℕ)
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    realProjectiveHomeomorphRealRankOneProj m (TauCeti.RealProjectiveSpace.mk m v) =
      projOfUnitVec v := by
  unfold realProjectiveHomeomorphRealRankOneProj
  have h := congrArg (fun e : TauCeti.RealProjectiveSpace m ≃ RealRankOneProj (m + 1) ↦
      e (TauCeti.RealProjectiveSpace.mk m v))
    (Continuous.toEquiv_homeoOfEquivCompactToT2
      (f := Equiv.ofBijective (projFromRP m) ⟨injective_projFromRP m, surjective_projFromRP m⟩)
      (continuous_projFromRP m))
  exact h.trans (projFromRP_mk m v)

@[simp]
theorem realRankOneProjHomeomorphRealProjective_projOfUnitVec (m : ℕ)
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    realRankOneProjHomeomorphRealProjective m (projOfUnitVec v) =
      TauCeti.RealProjectiveSpace.mk m v := by
  unfold realRankOneProjHomeomorphRealProjective
  rw [Homeomorph.symm_apply_eq]
  exact (realProjectiveHomeomorphRealRankOneProj_mk m v).symm

/-- Homeomorphism `RealRankOneProj 2 ≃ₜ Circle` via `RP¹ ≃ₜ Circle`. -/
noncomputable def realRankOneProjTwoHomeomorphCircle : RealRankOneProj 2 ≃ₜ Circle :=
  (realRankOneProjHomeomorphRealProjective 1).trans
    TauCeti.RealProjectiveSpace.Line.homeomorphCircle

@[simp]
theorem realRankOneProjTwoHomeomorphCircle_projOfUnitVec
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    realRankOneProjTwoHomeomorphCircle (projOfUnitVec v) =
      TauCeti.EuclideanSpace.sphereHomeomorphCircle v ^ 2 := by
  simp [realRankOneProjTwoHomeomorphCircle]

/-! ### Periodic eigenvector lift, monodromy parity, and `ℤ` vs `ℤˣ` classification -/

/-- Any continuous loop `P : C(Circle, RealRankOneProj (m + 1))` admits a continuous unit
eigenvector curve `v : C([-π, π], S^m)` satisfying `P(e^{ik}) v(k) = v(k)` and
`v(-π) = ±v(π)` (`\ref{e:sa}`, `main.tex:874–878`). -/
theorem exists_unitEigenvectorCurve {m : ℕ} (P : C(Circle, RealRankOneProj (m + 1))) :
    ∃ v : C(Set.Icc (-Real.pi) Real.pi, Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1),
      (∀ k : Set.Icc (-Real.pi) Real.pi,
        (P (Circle.exp k.1)).mat *ᵥ WithLp.ofLp (v k).1 = WithLp.ofLp (v k).1) ∧
      (v ⟨-Real.pi, neg_pi_mem_iccPi⟩ = v ⟨Real.pi, pi_mem_iccPi⟩ ∨
        v ⟨-Real.pi, neg_pi_mem_iccPi⟩ = -v ⟨Real.pi, pi_mem_iccPi⟩) := by
  let q : C(Set.Icc (-Real.pi) Real.pi, TauCeti.RealProjectiveSpace m) :=
    (⟨realRankOneProjHomeomorphRealProjective m,
      (realRankOneProjHomeomorphRealProjective m).continuous⟩ :
      C(RealRankOneProj (m + 1), TauCeti.RealProjectiveSpace m)).comp (P.comp iccPiToCircle)
  let k₀ : Set.Icc (-Real.pi) Real.pi := ⟨-Real.pi, neg_pi_mem_iccPi⟩
  obtain ⟨e₀, he₀⟩ := TauCeti.RealProjectiveSpace.mk_surjective m (q k₀)
  obtain ⟨v, ⟨_, hv⟩, -⟩ :=
    (TauCeti.RealProjectiveSpace.isCoveringMap_mk m).existsUnique_continuousMap_lifts_of_convex
      (convex_Icc (-Real.pi) Real.pi) q k₀ e₀ he₀
  refine ⟨v, fun k ↦ ?_, ?_⟩
  · have hmk : TauCeti.RealProjectiveSpace.mk m (v k) =
        realRankOneProjHomeomorphRealProjective m (P (Circle.exp k.1)) := by
      simpa [q, iccPiToCircle_apply] using congrFun hv k
    have hP : P (Circle.exp k.1) = projOfUnitVec (v k) := by
      have := congrArg (realProjectiveHomeomorphRealRankOneProj m) hmk.symm
      simpa [realRankOneProjHomeomorphRealProjective] using this
    rw [hP, projOfUnitVec_mat]
    ext i
    simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct]
    calc ∑ j : Fin (m + 1), (v k).1 i * (v k).1 j * (v k).1 j
        = (v k).1 i * (∑ j : Fin (m + 1), (v k).1 j * (v k).1 j) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = (v k).1 i * 1 := by
            have hd := dotProduct_self_of_mem_sphere (v k)
            simp only [dotProduct] at hd
            rw [hd]
      _ = (v k).1 i := mul_one _
  · rw [← TauCeti.RealProjectiveSpace.mk_eq_mk_iff m]
    have hL : TauCeti.RealProjectiveSpace.mk m (v ⟨-Real.pi, neg_pi_mem_iccPi⟩) =
        q ⟨-Real.pi, neg_pi_mem_iccPi⟩ := congrFun hv ⟨-Real.pi, neg_pi_mem_iccPi⟩
    have hR : TauCeti.RealProjectiveSpace.mk m (v ⟨Real.pi, pi_mem_iccPi⟩) =
        q ⟨Real.pi, pi_mem_iccPi⟩ := congrFun hv ⟨Real.pi, pi_mem_iccPi⟩
    have hexp : Circle.exp (-Real.pi) = Circle.exp Real.pi :=
      Circle.exp_eq_exp.mpr ⟨-1, by push_cast; ring⟩
    have hq : q ⟨-Real.pi, neg_pi_mem_iccPi⟩ = q ⟨Real.pi, pi_mem_iccPi⟩ := by
      simp [q, iccPiToCircle_apply, hexp]
    exact hL.trans (hq.trans hR.symm)

/-- Monodromy sign `±1` of a continuous loop `γ : C(Circle, TauCeti.RealProjectiveSpace m)`
measured by lifting along `TauCeti.RealProjectiveSpace.mk m`. -/
noncomputable def loopMonodromySign (m : ℕ) (γ : C(Circle, TauCeti.RealProjectiveSpace m)) : ℤˣ :=
  by
    classical
    let p := TauCeti.RealProjectiveSpace.isCoveringMap_mk m
    let e₀ := (TauCeti.RealProjectiveSpace.mk_surjective m (γ 1)).choose
    have he₀ : (γ.comp TauCeti.unitToCircle) 0 = TauCeti.RealProjectiveSpace.mk m e₀ := by
      simp [e₀, (TauCeti.RealProjectiveSpace.mk_surjective m (γ 1)).choose_spec]
    let Γ := p.liftPath (γ.comp TauCeti.unitToCircle) e₀ he₀
    exact if Γ 1 = e₀ then 1 else -1

theorem loopMonodromySign_eq_iff {m : ℕ} (γ : C(Circle, TauCeti.RealProjectiveSpace m))
    {e : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1}
    (he : TauCeti.RealProjectiveSpace.mk m e = γ 1)
    (Γ : C(unitInterval, Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1))
    (hΓ : TauCeti.RealProjectiveSpace.mk m ∘ Γ = γ.comp TauCeti.unitToCircle)
    (hΓ0 : Γ 0 = e) :
    Γ 1 = loopMonodromySign m γ • e := by
  classical
  let p := TauCeti.RealProjectiveSpace.isCoveringMap_mk m
  let e₀ := (TauCeti.RealProjectiveSpace.mk_surjective m (γ 1)).choose
  have he₀' : TauCeti.RealProjectiveSpace.mk m e₀ = γ 1 :=
    (TauCeti.RealProjectiveSpace.mk_surjective m (γ 1)).choose_spec
  have he₀ : (γ.comp TauCeti.unitToCircle) 0 = TauCeti.RealProjectiveSpace.mk m e₀ := by
    simp [he₀']
  let Γ₀ := p.liftPath (γ.comp TauCeti.unitToCircle) e₀ he₀
  have hmk_eq : TauCeti.RealProjectiveSpace.mk m e = TauCeti.RealProjectiveSpace.mk m e₀ :=
    he.trans he₀'.symm
  obtain ⟨u, hu⟩ : ∃ u : ℤˣ, u • e₀ = e := by
    rcases (TauCeti.RealProjectiveSpace.mk_eq_mk_iff m e e₀).mp hmk_eq with h1 | h2
    · exact ⟨1, by simp [h1]⟩
    · exact ⟨-1, by simp [h2]⟩
  let Γu : C(unitInterval, Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :=
    ⟨fun t ↦ u • Γ₀ t, continuous_const_smul u |>.comp Γ₀.continuous⟩
  have hΓu_comp : TauCeti.RealProjectiveSpace.mk m ∘ Γu = γ.comp TauCeti.unitToCircle := by
    ext t
    have hsmul : TauCeti.RealProjectiveSpace.mk m (u • Γ₀ t) =
        TauCeti.RealProjectiveSpace.mk m (Γ₀ t) := by
      obtain rfl | rfl := Int.units_eq_one_or u <;> simp
    have h0 := congrFun (p.liftPath_lifts (γ.comp TauCeti.unitToCircle) e₀ he₀) t
    simpa [Γu, hsmul] using h0
  have hΓu0 : Γu 0 = e := by
    change u • Γ₀ 0 = e
    rw [p.liftPath_zero, hu]
  have hΓ_eq : Γ = Γu := by
    rw [DFunLike.ext'_iff]
    exact p.eq_of_comp_eq Γ.continuous Γu.continuous (hΓ.trans hΓu_comp.symm) 0
      (hΓ0.trans hΓu0.symm)
  have hΓ0_end : Γ₀ 1 = loopMonodromySign m γ • e₀ := by
    have hmk1 : TauCeti.RealProjectiveSpace.mk m (Γ₀ 1) =
        TauCeti.RealProjectiveSpace.mk m e₀ := by
      have h1 : TauCeti.RealProjectiveSpace.mk m (Γ₀ 1) = (γ.comp TauCeti.unitToCircle) 1 :=
        congrFun (p.liftPath_lifts (γ.comp TauCeti.unitToCircle) e₀ he₀) 1
      have h1' : TauCeti.RealProjectiveSpace.mk m (Γ₀ 1) = γ 1 := by simpa using h1
      exact h1'.trans he₀'.symm
    change Γ₀ 1 = (if Γ₀ 1 = e₀ then (1 : ℤˣ) else -1) • e₀
    split_ifs with h1
    · simp [h1]
    · rcases (TauCeti.RealProjectiveSpace.mk_eq_mk_iff m (Γ₀ 1) e₀).mp hmk1 with h | h
      · exact absurd h h1
      · simp [h]
  calc Γ 1 = Γu 1 := congrArg (· 1) hΓ_eq
    _ = u • Γ₀ 1 := rfl
    _ = u • (loopMonodromySign m γ • e₀) := by rw [hΓ0_end]
    _ = (u * loopMonodromySign m γ) • e₀ := (mul_smul u (loopMonodromySign m γ) e₀).symm
    _ = (loopMonodromySign m γ * u) • e₀ := by rw [mul_comm]
    _ = loopMonodromySign m γ • e := by rw [mul_smul, hu]

theorem loopMonodromySign_eq_one_iff {m : ℕ} (γ : C(Circle, TauCeti.RealProjectiveSpace m))
    {e : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1}
    (he : TauCeti.RealProjectiveSpace.mk m e = γ 1)
    (Γ : C(unitInterval, Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1))
    (hΓ : TauCeti.RealProjectiveSpace.mk m ∘ Γ = γ.comp TauCeti.unitToCircle)
    (hΓ0 : Γ 0 = e) :
    loopMonodromySign m γ = 1 ↔ Γ 1 = e := by
  rw [loopMonodromySign_eq_iff γ he Γ hΓ hΓ0]
  constructor
  · intro h; rw [h, one_smul]
  · intro h
    obtain h1 | h1 := Int.units_eq_one_or (loopMonodromySign m γ)
    · exact h1
    · exfalso
      rw [h1, TauCeti.Sphere.neg_one_smul] at h
      exact (ne_neg_of_mem_sphere ℝ one_ne_zero e) h.symm

/-- Free homotopy invariance of `loopMonodromySign` on `[S¹, RP^m]`. -/
theorem loopMonodromySign_eq_of_homotopic {m : ℕ}
    {γ₀ γ₁ : C(Circle, TauCeti.RealProjectiveSpace m)} (h : γ₀.Homotopic γ₁) :
    loopMonodromySign m γ₀ = loopMonodromySign m γ₁ := by
  obtain ⟨H⟩ := h
  let p := TauCeti.RealProjectiveSpace.isCoveringMap_mk m
  obtain ⟨e₀, he₀⟩ := TauCeti.RealProjectiveSpace.mk_surjective m (γ₀ 1)
  let basePath : C(unitInterval, TauCeti.RealProjectiveSpace m) :=
    ⟨fun s ↦ H (s, 1), H.continuous.comp (continuous_id.prodMk continuous_const)⟩
  have hb0 : basePath 0 = TauCeti.RealProjectiveSpace.mk m e₀ := by
    simp [basePath, H.apply_zero, he₀]
  let b := p.liftPath basePath e₀ hb0
  let K : C(unitInterval × unitInterval, TauCeti.RealProjectiveSpace m) :=
    ⟨fun ts ↦ H (ts.2, TauCeti.unitToCircle ts.1),
      H.continuous.comp
        (continuous_snd.prodMk (TauCeti.unitToCircle.continuous.comp continuous_fst))⟩
  have hK0 (s : unitInterval) : K (0, s) = TauCeti.RealProjectiveSpace.mk m (b s) := by
    have hbs := congrFun (p.liftPath_lifts basePath e₀ hb0) s
    simpa [K, basePath] using hbs.symm
  let F := p.liftHomotopy K b hK0
  let S₁ : Set unitInterval := {s | F (1, s) = b s}
  let S₂ : Set unitInterval := {s | F (1, s) = -b s}
  have hS₁ : IsClosed S₁ :=
    isClosed_eq (F.continuous.comp (continuous_const.prodMk continuous_id)) b.continuous
  have hS₂ : IsClosed S₂ :=
    isClosed_eq (F.continuous.comp (continuous_const.prodMk continuous_id))
      (Continuous.subtype_mk (continuous_subtype_val.comp b.continuous |>.neg) _)
  have hcov : S₁ ∪ S₂ = Set.univ := by
    ext s
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true, S₁, S₂]
    rw [← TauCeti.RealProjectiveSpace.mk_eq_mk_iff m]
    have hF1 : TauCeti.RealProjectiveSpace.mk m (F (1, s)) = K (1, s) :=
      congrFun (p.liftHomotopy_lifts K b hK0) (1, s)
    have hbs : TauCeti.RealProjectiveSpace.mk m (b s) = basePath s :=
      congrFun (p.liftPath_lifts basePath e₀ hb0) s
    have hbs' : TauCeti.RealProjectiveSpace.mk m (b s) = K (1, s) := by
      simpa [K, basePath] using hbs
    exact hF1.trans hbs'.symm
  have hdisj : Disjoint S₁ S₂ := by
    rw [Set.disjoint_left]
    intro s hs1 hs2
    exact (ne_neg_of_mem_sphere ℝ one_ne_zero (b s)) (hs1.symm.trans hs2)
  have hclopen : IsClopen S₁ := by
    have hcomp : S₁ᶜ = S₂ := by
      ext s
      simp only [Set.mem_compl_iff]
      constructor
      · intro hs
        have hmem : s ∈ S₁ ∪ S₂ := hcov ▸ Set.mem_univ s
        exact hmem.resolve_left hs
      · intro hs2 hs1
        exact Set.disjoint_left.mp hdisj hs1 hs2
    exact ⟨hS₁, isClosed_compl_iff.mp (hcomp ▸ hS₂)⟩
  have h01 : (0 : unitInterval) ∈ S₁ ↔ (1 : unitInterval) ∈ S₁ := by
    rcases isClopen_iff.mp hclopen with hE | hU
    · simp [hE]
    · simp [hU]
  let Γ₀ : C(unitInterval, Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :=
    ⟨fun t ↦ F (t, 0), F.continuous.comp (continuous_id.prodMk continuous_const)⟩
  let Γ₁ : C(unitInterval, Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :=
    ⟨fun t ↦ F (t, 1), F.continuous.comp (continuous_id.prodMk continuous_const)⟩
  have hb0_eq : b 0 = e₀ := p.liftPath_zero basePath e₀ hb0
  have hb1_mk : TauCeti.RealProjectiveSpace.mk m (b 1) = γ₁ 1 := by
    have hbs : TauCeti.RealProjectiveSpace.mk m (b 1) = basePath 1 :=
      congrFun (p.liftPath_lifts basePath e₀ hb0) 1
    simpa [basePath, H.apply_one] using hbs
  have hΓ₀_comp : TauCeti.RealProjectiveSpace.mk m ∘ Γ₀ = γ₀.comp TauCeti.unitToCircle := by
    ext t
    have hFt : TauCeti.RealProjectiveSpace.mk m (F (t, 0)) = K (t, 0) :=
      congrFun (p.liftHomotopy_lifts K b hK0) (t, 0)
    simpa [Γ₀, K, H.apply_zero] using hFt
  have hΓ₁_comp : TauCeti.RealProjectiveSpace.mk m ∘ Γ₁ = γ₁.comp TauCeti.unitToCircle := by
    ext t
    have hFt : TauCeti.RealProjectiveSpace.mk m (F (t, 1)) = K (t, 1) :=
      congrFun (p.liftHomotopy_lifts K b hK0) (t, 1)
    simpa [Γ₁, K, H.apply_one] using hFt
  have hΓ₀_0 : Γ₀ 0 = e₀ := by
    change F (0, 0) = e₀
    rw [p.liftHomotopy_zero, hb0_eq]
  have hΓ₁_0 : Γ₁ 0 = b 1 := by
    change F (0, 1) = b 1
    rw [p.liftHomotopy_zero]
  have h0_eq : loopMonodromySign m γ₀ = 1 ↔ (0 : unitInterval) ∈ S₁ := by
    rw [loopMonodromySign_eq_one_iff γ₀ he₀ Γ₀ hΓ₀_comp hΓ₀_0]
    simp [S₁, Γ₀, hb0_eq]
  have h1_eq : loopMonodromySign m γ₁ = 1 ↔ (1 : unitInterval) ∈ S₁ := by
    rw [loopMonodromySign_eq_one_iff γ₁ hb1_mk Γ₁ hΓ₁_comp hΓ₁_0]
    simp [S₁, Γ₁]
  have hiff : loopMonodromySign m γ₀ = 1 ↔ loopMonodromySign m γ₁ = 1 :=
    h0_eq.trans (h01.trans h1_eq.symm)
  obtain h_0 | h_0 := Int.units_eq_one_or (loopMonodromySign m γ₀) <;>
    obtain h_1 | h_1 := Int.units_eq_one_or (loopMonodromySign m γ₁) <;>
    simp_all

/-- Monodromy parity invariant `[S¹, RP^m] → ℤˣ` (`main.tex:876–878`). -/
noncomputable def realProjMonodromySign (m : ℕ) :
    ContinuousMap.FreeHomotopySet Circle (TauCeti.RealProjectiveSpace m) → ℤˣ :=
  Quotient.lift (loopMonodromySign m) fun _ _ h ↦ loopMonodromySign_eq_of_homotopic h

@[simp]
theorem realProjMonodromySign_mk (m : ℕ) (γ : C(Circle, TauCeti.RealProjectiveSpace m)) :
    realProjMonodromySign m (ContinuousMap.FreeHomotopySet.mk γ) = loopMonodromySign m γ := by
  unfold realProjMonodromySign
  exact Quotient.lift_mk (loopMonodromySign m) _ γ

/-- Free homotopy classes `[Circle, Circle]` are classified by `ContinuousMap.circleDegree : ℤ`. -/
noncomputable def freeHomotopySetCircleEquivInt :
    ContinuousMap.FreeHomotopySet Circle Circle ≃ ℤ where
  toFun := Quotient.lift ContinuousMap.circleDegree fun _ _ h ↦
    ContinuousMap.circleDegree_eq_of_homotopic h
  invFun n := ContinuousMap.FreeHomotopySet.mk (Circle.zpowContinuousMap n)
  left_inv q := by
    induction q using ContinuousMap.FreeHomotopySet.ind with
    | h f =>
      simp only [ContinuousMap.FreeHomotopySet.mk_eq_mk_iff]
      exact (ContinuousMap.homotopic_zpowContinuousMap_circleDegree f).symm
  right_inv n := ContinuousMap.circleDegree_zpowContinuousMap n

@[simp]
theorem freeHomotopySetCircleEquivInt_mk (f : C(Circle, Circle)) :
    freeHomotopySetCircleEquivInt (ContinuousMap.FreeHomotopySet.mk f) = f.circleDegree := by
  unfold freeHomotopySetCircleEquivInt
  rfl

@[simp]
theorem freeHomotopySetCircleEquivInt_symm_apply (n : ℤ) :
    freeHomotopySetCircleEquivInt.symm n =
      ContinuousMap.FreeHomotopySet.mk (Circle.zpowContinuousMap n) := by
  unfold freeHomotopySetCircleEquivInt
  rfl

/-- For `n = 2`, free homotopy classes of periodic real rank-1 projections `[S¹, RealRankOneProj 2]`
are classified by `ℤ` (`main.tex:880, 890`). -/
noncomputable def freeHomotopySetRealRankOneProjTwoEquivInt :
    ContinuousMap.FreeHomotopySet Circle (RealRankOneProj 2) ≃ ℤ :=
  ((ContinuousMap.HomotopyEquiv.refl Circle).freeHomotopySetCongr
    realRankOneProjTwoHomeomorphCircle.toHomotopyEquiv).trans freeHomotopySetCircleEquivInt

@[simp]
theorem freeHomotopySetRealRankOneProjTwoEquivInt_mk (P : C(Circle, RealRankOneProj 2)) :
    freeHomotopySetRealRankOneProjTwoEquivInt (ContinuousMap.FreeHomotopySet.mk P) =
      (ContinuousMap.comp ⟨realRankOneProjTwoHomeomorphCircle,
        realRankOneProjTwoHomeomorphCircle.continuous⟩ P).circleDegree := by
  unfold freeHomotopySetRealRankOneProjTwoEquivInt
  rw [Equiv.trans_apply, ContinuousMap.HomotopyEquiv.freeHomotopySetCongr_mk,
    freeHomotopySetCircleEquivInt_mk]
  rfl

/-- The planar `x-z` winding Bloch Hamiltonian `cos(n k) σ_x + sin(n k) σ_z` (`main.tex:881`). -/
noncomputable def realXZLoop (n : ℤ) : C(Circle, Matrix (Fin 2) (Fin 2) ℂ) where
  toFun z := TauCeti.pauli ![((z ^ n : Circle) : ℂ).re, 0, ((z ^ n : Circle) : ℂ).im]
  continuous_toFun := by
    refine continuous_pauli_comp ?_
    have hz : Continuous fun z : Circle ↦ ((z ^ n : Circle) : ℂ) :=
      continuous_subtype_val.comp (continuous_zpow n)
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · exact Complex.continuous_re.comp hz
    · exact continuous_const
    · exact Complex.continuous_im.comp hz

@[simp]
theorem realXZLoop_apply (n : ℤ) (z : Circle) :
    realXZLoop n z = TauCeti.pauli ![((z ^ n : Circle) : ℂ).re, 0, ((z ^ n : Circle) : ℂ).im] := by
  unfold realXZLoop; rfl

theorem realXZLoop_exp (n : ℤ) (k : ℝ) :
    realXZLoop n (Circle.exp k) =
      (Real.cos (n * k) : ℂ) • sigmaX + (Real.sin (n * k) : ℂ) • sigmaZ := by
  have hexp : (((Circle.exp k ^ n : Circle) : ℂ)) = Complex.exp (((n * k : ℝ) : ℂ) * I) := by
    rw [Circle.coe_zpow, Circle.coe_exp, ← Complex.exp_int_mul]
    congr 1; push_cast; ring
  have hre : ((Circle.exp k ^ n : Circle) : ℂ).re = Real.cos (n * k) := by
    rw [hexp, Complex.exp_ofReal_mul_I_re]
  have him : ((Circle.exp k ^ n : Circle) : ℂ).im = Real.sin (n * k) := by
    rw [hexp, Complex.exp_ofReal_mul_I_im]
  rw [realXZLoop_apply, hre, him, pauli_eq_sum]
  simp

theorem isGappedBlochLoop_realXZLoop (n : ℤ) : IsGappedBlochLoop (realXZLoop n) := by
  rw [isGappedBlochLoop_def]
  intro z
  rw [realXZLoop_apply, isGappedHermitian_pauli]
  intro h0
  have hre := congrFun h0 0
  have him := congrFun h0 2
  simp at hre him
  have h1 : Complex.normSq ((z ^ n : Circle) : ℂ) = 1 := by
    rw [Complex.normSq_eq_norm_sq, Circle.norm_coe, one_pow]
  simp only [Circle.coe_zpow, Complex.normSq_apply, hre, him] at h1
  norm_num at h1

theorem realXZLoop_map_star (n : ℤ) (z : Circle) : (realXZLoop n z).map star = realXZLoop n z := by
  rw [realXZLoop_apply, conj_pauli]
  simp

/-- Ground-state projection loop `C(Circle, RealRankOneProj 2)` of the planar `x-z` Hamiltonian
`cos(nk) σ_x + sin(nk) σ_z`. -/
noncomputable def groundStateProjRealXZLoop (n : ℤ) : C(Circle, RealRankOneProj 2) :=
  groundStateProjRealLoop (realXZLoop n) (isGappedBlochLoop_realXZLoop n) (realXZLoop_map_star n)

/-- On `groundStateProjRealXZLoop n`, the `ℤ`-classification invariant equals `-n` (because the
real eigenvector `v(k) = (cos θ(k), sin θ(k))` rotates at half angle `θ(k) = -n k / 2 - π / 4`,
so the squared complex coordinate `e^{2iθ(k)} = -i e^{-ink}` has circle degree `-n`,
`main.tex:881`). -/
theorem freeHomotopySetRealRankOneProjTwoEquivInt_realXZLoop (n : ℤ) :
    freeHomotopySetRealRankOneProjTwoEquivInt
        (ContinuousMap.FreeHomotopySet.mk (groundStateProjRealXZLoop n)) = -n := by
  rw [freeHomotopySetRealRankOneProjTwoEquivInt_mk]
  have hcomp : ContinuousMap.comp ⟨realRankOneProjTwoHomeomorphCircle,
      realRankOneProjTwoHomeomorphCircle.continuous⟩ (groundStateProjRealXZLoop n) =
        ContinuousMap.const Circle (Circle.exp (-Real.pi / 2)) * Circle.zpowContinuousMap (-n) := by
    ext z
    obtain ⟨k, rfl⟩ := Circle.exp_surjective z
    let θ : ℝ := -n * k / 2 - Real.pi / 4
    let v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      TauCeti.EuclideanSpace.sphereHomeomorphCircle.symm (Circle.exp θ)
    have hv_vec : WithLp.ofLp (v : EuclideanSpace ℝ (Fin 2)) = !₂[Real.cos θ, Real.sin θ] := by
      simp [v]
    have hv_proj : groundStateProjRealXZLoop n (Circle.exp k) = projOfUnitVec v := by
      apply RealRankOneProj.ext
      have hmap : ((groundStateProjRealXZLoop n (Circle.exp k)).mat.map Complex.ofReal) =
          (projOfUnitVec v).mat.map Complex.ofReal := by
        have hg := realRankOneProjOfRealGapped_map_ofReal
          ((isGappedBlochLoop_def _).mp (isGappedBlochLoop_realXZLoop n) (Circle.exp k))
          (realXZLoop_map_star n (Circle.exp k))
        change ((groundStateProjRealXZLoop n (Circle.exp k)).mat.map Complex.ofReal) = _ at hg
        rw [hg, groundStateProj_def]
        have hexp : (((Circle.exp k ^ n : Circle) : ℂ)) =
            Complex.exp (((n * k : ℝ) : ℂ) * I) := by
          rw [Circle.coe_zpow, Circle.coe_exp, ← Complex.exp_int_mul]
          congr 1; push_cast; ring
        have hre : ((Circle.exp k ^ n : Circle) : ℂ).re = Real.cos (n * k) := by
          rw [hexp, Complex.exp_ofReal_mul_I_re]
        have him : ((Circle.exp k ^ n : Circle) : ℂ).im = Real.sin (n * k) := by
          rw [hexp, Complex.exp_ofReal_mul_I_im]
        have hb : blochVec (realXZLoop n (Circle.exp k)) =
            ![Real.cos (n * k), 0, Real.sin (n * k)] := by
          rw [realXZLoop_apply, blochVec_pauli, hre, him]
        have hnorm : ‖blochVecL2 (realXZLoop n (Circle.exp k))‖ = 1 := by
          have hsq : ‖blochVecL2 (realXZLoop n (Circle.exp k))‖ ^ 2 = 1 := by
            rw [EuclideanSpace.norm_sq_eq]
            simp only [Fin.sum_univ_three, blochVecL2_apply, hb, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val_two, Real.norm_eq_abs, sq_abs, ne_eq,
              OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
            exact Real.cos_sq_add_sin_sq _
          nlinarith [norm_nonneg (blochVecL2 (realXZLoop n (Circle.exp k)))]
        have hxhat : WithLp.ofLp (unitBlochVec (realXZLoop n (Circle.exp k))
            ((isGappedBlochLoop_def _).mp (isGappedBlochLoop_realXZLoop n)
              (Circle.exp k)) : EuclideanSpace ℝ (Fin 3)) =
            ![Real.cos (n * k), 0, Real.sin (n * k)] := by
          ext i
          rw [coe_unitBlochVec, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, blochVecL2_apply,
            hnorm, inv_one, one_mul, hb]
        rw [hxhat, pauli_eq_sum]
        have hcos2 : Real.cos (2 * θ) = -Real.sin (n * k) := by
          have h2θ : 2 * θ = -(n * k + Real.pi / 2) := by dsimp [θ]; ring
          rw [h2θ, Real.cos_neg, Real.cos_add_pi_div_two]
        have hsin2 : Real.sin (2 * θ) = -Real.cos (n * k) := by
          have h2θ : 2 * θ = -(n * k + Real.pi / 2) := by dsimp [θ]; ring
          rw [h2θ, Real.sin_neg, Real.sin_add_pi_div_two]
        have hc2 : (1 - Real.sin (n * k)) / 2 = Real.cos θ * Real.cos θ := by
          rw [← sq]; linarith [Real.cos_two_mul θ, Real.cos_sq_add_sin_sq θ, hcos2]
        have hs2 : (1 + Real.sin (n * k)) / 2 = Real.sin θ * Real.sin θ := by
          rw [← sq]; linarith [Real.cos_two_mul θ, Real.cos_sq_add_sin_sq θ, hcos2]
        have hcs : -Real.cos (n * k) / 2 = Real.cos θ * Real.sin θ := by
          linarith [Real.sin_two_mul θ, hsin2]
        have hsc : -Real.cos (n * k) / 2 = Real.sin θ * Real.cos θ := by
          linarith [Real.sin_two_mul θ, hsin2]
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp only [one_div, Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, cons_val_zero,
            sigmaX_apply, smul_of, smul_cons, smul_eq_mul, mul_zero, mul_one, smul_empty,
            cons_val_one, ofReal_zero, sigmaY_apply, zero_smul, add_zero, cons_val, sigmaZ_apply,
            mul_neg, of_add_of, add_cons, head_cons, zero_add, tail_cons, empty_add_empty,
            Fin.zero_eta, Fin.mk_one, Matrix.smul_apply, Matrix.sub_apply, one_apply_eq, ne_eq,
            zero_ne_one, one_ne_zero, not_false_eq_true, one_apply_ne, of_apply, cons_val',
            cons_val_fin_one, zero_sub, sub_neg_eq_add, projOfUnitVec_mat, hv_vec, vecMulVec_cons,
            map_apply, ofReal_mul]
        · rw [← Complex.ofReal_mul, ← hc2]; push_cast; ring
        · rw [← Complex.ofReal_mul, ← hcs]; push_cast; ring
        · rw [← Complex.ofReal_mul, ← hsc]; push_cast; ring
        · rw [← Complex.ofReal_mul, ← hs2]; push_cast; ring
      ext i j
      exact Complex.ofReal_injective (congrFun₂ hmap i j)
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk]
    rw [hv_proj, realRankOneProjTwoHomeomorphCircle_projOfUnitVec]
    simp only [ContinuousMap.mul_apply, ContinuousMap.const_apply, Circle.zpowContinuousMap_apply,
      v, TauCeti.EuclideanSpace.sphereHomeomorphCircle.apply_symm_apply]
    rw [Circle.coe_mul, Circle.coe_pow, Circle.coe_zpow, Circle.coe_exp, Circle.coe_exp,
      Circle.coe_exp, ← Complex.exp_nat_mul, ← Complex.exp_int_mul, ← Complex.exp_add]
    congr 1
    dsimp [θ]
    push_cast
    ring
  rw [hcomp, ContinuousMap.circleDegree_mul, ContinuousMap.circleDegree_const, zero_add,
    ContinuousMap.circleDegree_zpowContinuousMap]

theorem realProjMonodromySign_one_symm_zpow (n : ℤ) :
    realProjMonodromySign 1 (ContinuousMap.FreeHomotopySet.mk
        (ContinuousMap.comp ⟨TauCeti.RealProjectiveSpace.Line.homeomorphCircle.symm,
          TauCeti.RealProjectiveSpace.Line.homeomorphCircle.symm.continuous⟩
          (Circle.zpowContinuousMap n))) =
      if Even n then 1 else -1 := by
  rw [realProjMonodromySign_mk]
  let f : C(Circle, TauCeti.RealProjectiveSpace 1) :=
    ContinuousMap.comp ⟨TauCeti.RealProjectiveSpace.Line.homeomorphCircle.symm,
      TauCeti.RealProjectiveSpace.Line.homeomorphCircle.symm.continuous⟩
      (Circle.zpowContinuousMap n)
  let e : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    TauCeti.EuclideanSpace.sphereHomeomorphCircle.symm 1
  have he : TauCeti.RealProjectiveSpace.mk 1 e = f 1 := by
    apply TauCeti.RealProjectiveSpace.Line.homeomorphCircle.injective
    simp [f, e]
  let Γ : C(unitInterval, Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    ⟨fun t ↦ TauCeti.EuclideanSpace.sphereHomeomorphCircle.symm
        (Circle.exp (n * Real.pi * (t : ℝ))),
      TauCeti.EuclideanSpace.sphereHomeomorphCircle.symm.continuous.comp
        (Circle.exp.continuous.comp (continuous_const.mul continuous_subtype_val))⟩
  have hΓ : TauCeti.RealProjectiveSpace.mk 1 ∘ Γ = f.comp TauCeti.unitToCircle := by
    ext t
    apply TauCeti.RealProjectiveSpace.Line.homeomorphCircle.injective
    simp only [Function.comp_apply, ContinuousMap.coe_comp, ContinuousMap.coe_mk, f, Γ,
      TauCeti.RealProjectiveSpace.Line.homeomorphCircle_apply,
      TauCeti.RealProjectiveSpace.Line.toCircle_apply_mk,
      TauCeti.EuclideanSpace.sphereHomeomorphCircle.apply_symm_apply,
      Homeomorph.apply_symm_apply, Circle.zpowContinuousMap_apply, TauCeti.unitToCircle_apply]
    ext1
    rw [Circle.coe_pow, Circle.coe_zpow, Circle.coe_exp, Circle.coe_exp,
      ← Complex.exp_nat_mul, ← Complex.exp_int_mul]
    congr 1; push_cast; ring
  have hΓ0 : Γ 0 = e := by simp [Γ, e]
  have hΓ1 : Γ 1 = (if Even n then (1 : ℤˣ) else -1) • e := by
    have hexp : Circle.exp (n * Real.pi * ((1 : unitInterval) : ℝ)) = (-1 : Circle) ^ n := by
      ext1
      rw [Circle.coe_zpow, Circle.coe_exp, Set.Icc.coe_one, mul_one,
        show ((-1 : Circle) : ℂ) = Complex.exp (Real.pi * I) by simp, ← Complex.exp_int_mul]
      congr 1; push_cast; ring
    have hpow : (-1 : Circle) ^ n = if Even n then (1 : Circle) else -1 := by
      rcases Int.even_or_odd' n with ⟨k, rfl | rfl⟩
      · have h2k : Even (2 * k) := even_two_mul k
        have hsq : (-1 : Circle) ^ (2 : ℤ) = 1 := by ext1; norm_num
        rw [_root_.zpow_mul, hsq, _root_.one_zpow]
        simp [h2k]
      · have h2k1 : ¬ Even (2 * k + 1) := by
          intro h
          obtain ⟨r, hr⟩ := h
          omega
        have hsq : (-1 : Circle) ^ (2 : ℤ) = 1 := by ext1; norm_num
        rw [_root_.zpow_add, _root_.zpow_mul, hsq, _root_.one_zpow, one_mul, zpow_one]
        simp [h2k1]
    have hsymm_neg : TauCeti.EuclideanSpace.sphereHomeomorphCircle.symm (-1) = -e := by
      apply TauCeti.EuclideanSpace.sphereHomeomorphCircle.injective
      simp [e, TauCeti.EuclideanSpace.sphereHomeomorphCircle_neg]
    simp only [Γ, ContinuousMap.coe_mk, hexp, hpow]
    split_ifs
    · simp [e]
    · simp [hsymm_neg, TauCeti.Sphere.neg_one_smul]
  have hmon := loopMonodromySign_eq_iff f he Γ hΓ hΓ0
  rw [hΓ1] at hmon
  exact IsCancelSMul.right_cancel _ _ e hmon.symm

/-- For `n = m + 1 ≥ 3` (`2 ≤ m`), `realProjMonodromySign m : [S¹, RP^m] → ℤˣ` is bijective
(`main.tex:883–891`). -/
theorem realProjMonodromySign_bijective {m : ℕ} (hm : 2 ≤ m) :
    Function.Bijective (realProjMonodromySign m) := by
  have : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :=
    TauCeti.simplyConnectedSpace_sphere_euclideanSpace hm
  have hsurj : Function.Surjective (realProjMonodromySign m) := by
    intro u
    obtain rfl | rfl := Int.units_eq_one_or u
    · obtain ⟨e₀⟩ := TauCeti.RealProjectiveSpace.instNonemptySphere m
      let γ : C(Circle, TauCeti.RealProjectiveSpace m) :=
        ContinuousMap.const Circle (TauCeti.RealProjectiveSpace.mk m e₀)
      refine ⟨ContinuousMap.FreeHomotopySet.mk γ, ?_⟩
      rw [realProjMonodromySign_mk]
      exact (loopMonodromySign_eq_one_iff γ rfl (ContinuousMap.const unitInterval e₀) rfl rfl).mpr
        rfl
    · obtain ⟨e₀⟩ := TauCeti.RealProjectiveSpace.instNonemptySphere m
      let αs : Path e₀ (-e₀) := PathConnectedSpace.somePath e₀ (-e₀)
      let γ : C(Circle, TauCeti.RealProjectiveSpace m) :=
        descendToCircle (αs.map (TauCeti.RealProjectiveSpace.continuous_mk m)).toContinuousMap
          (by simp)
      refine ⟨ContinuousMap.FreeHomotopySet.mk γ, ?_⟩
      rw [realProjMonodromySign_mk]
      have he : TauCeti.RealProjectiveSpace.mk m e₀ = γ 1 := by
        have h0 := descendToCircle_unitToCircle
          (αs.map (TauCeti.RealProjectiveSpace.continuous_mk m)).toContinuousMap (by simp) 0
        simpa [γ] using h0.symm
      have hcomp : TauCeti.RealProjectiveSpace.mk m ∘ αs.toContinuousMap =
          γ.comp TauCeti.unitToCircle := by
        ext t
        have hd := descendToCircle_unitToCircle
          (αs.map (TauCeti.RealProjectiveSpace.continuous_mk m)).toContinuousMap (by simp) t
        exact hd.symm
      have hmon := loopMonodromySign_eq_iff γ he αs.toContinuousMap hcomp αs.source
      have hα1 : αs.toContinuousMap 1 = (-1 : ℤˣ) • e₀ := by
        simp [αs.target]
      rw [hα1] at hmon
      exact IsCancelSMul.right_cancel _ _ e₀ hmon.symm
  obtain ⟨e₀⟩ := TauCeti.RealProjectiveSpace.instNonemptySphere m
  let x₀ : TauCeti.RealProjectiveSpace m := TauCeti.RealProjectiveSpace.mk m e₀
  let eFG : FundamentalGroup (TauCeti.RealProjectiveSpace m) x₀ ≃* ℤˣ :=
    TauCeti.RealProjectiveSpace.fundamentalGroupMulEquivAt m hm x₀
  have hsimple : TopologicalSpace.IsNSimpleAt 1 (TauCeti.RealProjectiveSpace m) x₀ := by
    rw [TopologicalSpace.isNSimpleAt_one_iff_mul_comm]
    intro g h
    apply eFG.injective
    simp [mul_comm]
  let eRP : ℤˣ ≃ ContinuousMap.FreeHomotopySet Circle (TauCeti.RealProjectiveSpace m) :=
    eFG.symm.toEquiv.trans
      (HomotopyGroup.pi1MulEquivFundamentalGroup.symm.toEquiv.trans
        (hsimple.freeSphereEquiv.trans
          (TauCeti.EuclideanSpace.sphereHomeomorphCircle.toHomotopyEquiv.freeHomotopySetCongr
            (ContinuousMap.HomotopyEquiv.refl (TauCeti.RealProjectiveSpace m)))))
  have hcomp_surj : Function.Surjective (realProjMonodromySign m ∘ eRP) :=
    hsurj.comp eRP.surjective
  have hcomp_bij : Function.Bijective (realProjMonodromySign m ∘ eRP) :=
    ⟨Finite.injective_iff_surjective.mpr hcomp_surj, hcomp_surj⟩
  have hfac : realProjMonodromySign m = (realProjMonodromySign m ∘ eRP) ∘ eRP.symm := by
    ext q
    simp
  rw [hfac]
  exact hcomp_bij.comp eRP.symm.bijective

/-- For `n = m + 1 ≥ 3` (`2 ≤ m`), `[S¹, RP^m] ≃ ℤˣ` (`main.tex:883–891`). -/
noncomputable def freeHomotopySetRealProjectiveEquivUnits {m : ℕ} (hm : 2 ≤ m) :
    ContinuousMap.FreeHomotopySet Circle (TauCeti.RealProjectiveSpace m) ≃ ℤˣ :=
  Equiv.ofBijective (realProjMonodromySign m) (realProjMonodromySign_bijective hm)

@[simp]
theorem freeHomotopySetRealProjectiveEquivUnits_apply {m : ℕ} (hm : 2 ≤ m)
    (q : ContinuousMap.FreeHomotopySet Circle (TauCeti.RealProjectiveSpace m)) :
    freeHomotopySetRealProjectiveEquivUnits hm q = realProjMonodromySign m q := by
  unfold freeHomotopySetRealProjectiveEquivUnits
  rfl

/-- For `n = m + 1 ≥ 3` (`2 ≤ m`), `[S¹, RealRankOneProj (m + 1)] ≃ ℤˣ` (`main.tex:883–891`). -/
noncomputable def freeHomotopySetRealRankOneProjEquivUnits {m : ℕ} (hm : 2 ≤ m) :
    ContinuousMap.FreeHomotopySet Circle (RealRankOneProj (m + 1)) ≃ ℤˣ :=
  ((ContinuousMap.HomotopyEquiv.refl Circle).freeHomotopySetCongr
    (realRankOneProjHomeomorphRealProjective m).toHomotopyEquiv).trans
    (freeHomotopySetRealProjectiveEquivUnits hm)

@[simp]
theorem freeHomotopySetRealRankOneProjEquivUnits_mk {m : ℕ} (hm : 2 ≤ m)
    (P : C(Circle, RealRankOneProj (m + 1))) :
    freeHomotopySetRealRankOneProjEquivUnits hm (ContinuousMap.FreeHomotopySet.mk P) =
      realProjMonodromySign m (ContinuousMap.FreeHomotopySet.mk
        (ContinuousMap.comp ⟨realRankOneProjHomeomorphRealProjective m,
          (realRankOneProjHomeomorphRealProjective m).continuous⟩ P)) := by
  unfold freeHomotopySetRealRankOneProjEquivUnits
  rw [Equiv.trans_apply, ContinuousMap.HomotopyEquiv.freeHomotopySetCongr_mk,
    freeHomotopySetRealProjectiveEquivUnits_apply]
  rfl

/-! ### Fragile stabilization map (`main.tex:858–863, 895–896`) -/

/-- Canonical equivalence `Fin (m + 1) ⊕ Fin k ≃ Fin (m + k + 1)` for block stabilization. -/
noncomputable def sumFinEquiv (m k : ℕ) : Fin (m + 1) ⊕ Fin k ≃ Fin (m + k + 1) :=
  finSumFinEquiv.trans (finCongr (Nat.add_right_comm m 1 k))

/-- Stabilization embedding `P ↦ diag(P, 0)` from `(m + 1) × (m + 1)` real rank-1 projections to
`(m + k + 1) × (m + k + 1)` real rank-1 projections (`main.tex:858–863`). -/
noncomputable def stabilizeRealRankOneProj (m k : ℕ) :
    C(RealRankOneProj (m + 1), RealRankOneProj (m + k + 1)) where
  toFun P :=
    { mat := Matrix.reindex (sumFinEquiv m k) (sumFinEquiv m k)
        (Matrix.fromBlocks P.mat 0 0 0)
      isHermitian := by
        change (Matrix.reindex (sumFinEquiv m k) (sumFinEquiv m k)
          (Matrix.fromBlocks P.mat 0 0 0))ᴴ = _
        simp only [Matrix.conjTranspose_reindex, Matrix.fromBlocks_conjTranspose, P.isHermitian.eq,
          conjTranspose_zero]
      mul_self := by
        ext i j
        simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
        rw [Equiv.sum_comp (sumFinEquiv m k).symm
          (fun c ↦ Matrix.fromBlocks P.mat 0 0 0 ((sumFinEquiv m k).symm i) c *
            Matrix.fromBlocks P.mat 0 0 0 c ((sumFinEquiv m k).symm j)),
          ← Matrix.mul_apply, Matrix.fromBlocks_multiply]
        simp [P.mul_self]
      trace_eq_one := by
        simp only [Matrix.trace, Matrix.diag, Matrix.reindex_apply, Matrix.submatrix_apply]
        rw [Equiv.sum_comp (sumFinEquiv m k).symm (fun c ↦ Matrix.fromBlocks P.mat 0 0 0 c c)]
        simpa [Matrix.trace, Matrix.diag, Fintype.sum_sum_type] using P.trace_eq_one }
  continuous_toFun := by
    rw [(isEmbedding_realRankOneProj_mat (m + k + 1)).continuous_iff]
    refine continuous_matrix fun i j ↦ ?_
    change Continuous fun P : RealRankOneProj (m + 1) ↦
      Matrix.fromBlocks P.mat 0 0 0 ((sumFinEquiv m k).symm i) ((sumFinEquiv m k).symm j)
    rcases (sumFinEquiv m k).symm i with a | a <;>
      rcases (sumFinEquiv m k).symm j with b | b
    · exact (continuous_apply b).comp
        ((continuous_apply a).comp (isEmbedding_realRankOneProj_mat (m + 1)).continuous)
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const

theorem stabilizeRealRankOneProj_mat (m k : ℕ) (P : RealRankOneProj (m + 1)) :
    (stabilizeRealRankOneProj m k P).mat =
      Matrix.reindex (sumFinEquiv m k) (sumFinEquiv m k) (Matrix.fromBlocks P.mat 0 0 0) := by
  unfold stabilizeRealRankOneProj; rfl

private noncomputable def embedSphere (m k : ℕ) :
    C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + k + 1))) 1) where
  toFun v :=
    ⟨WithLp.toLp 2 (Sum.elim (WithLp.ofLp (v : EuclideanSpace ℝ (Fin (m + 1)))) 0 ∘
        (sumFinEquiv m k).symm), by
      rw [Metric.mem_sphere, dist_zero_right]
      have hsq : ‖WithLp.toLp 2 (Sum.elim (WithLp.ofLp (v : EuclideanSpace ℝ (Fin (m + 1)))) 0 ∘
          (sumFinEquiv m k).symm)‖ ^ 2 =
          ‖(v : EuclideanSpace ℝ (Fin (m + 1)))‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        change ∑ i, ‖Sum.elim (WithLp.ofLp (v : EuclideanSpace ℝ (Fin (m + 1)))) 0
            ((sumFinEquiv m k).symm i)‖ ^ 2 = _
        rw [Equiv.sum_comp (sumFinEquiv m k).symm
          (fun y ↦ ‖(Sum.elim (WithLp.ofLp (v : EuclideanSpace ℝ (Fin (m + 1)))) 0) y‖ ^ 2)]
        simp [Fintype.sum_sum_type]
      have hv1 : ‖(v : EuclideanSpace ℝ (Fin (m + 1)))‖ = 1 :=
        mem_sphere_zero_iff_norm.mp v.2
      nlinarith [norm_nonneg (WithLp.toLp 2 (Sum.elim (WithLp.ofLp (v :
        EuclideanSpace ℝ (Fin (m + 1)))) 0 ∘ (sumFinEquiv m k).symm))]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine (PiLp.continuous_toLp 2 _).comp ?_
    refine continuous_pi fun i ↦ ?_
    change Continuous fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ↦
      Sum.elim (WithLp.ofLp (v : EuclideanSpace ℝ (Fin (m + 1)))) 0 ((sumFinEquiv m k).symm i)
    rcases (sumFinEquiv m k).symm i with a | a
    · exact (continuous_apply a).comp ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val)
    · exact continuous_const

private lemma embedSphere_smul (m k : ℕ) (u : ℤˣ)
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    embedSphere m k (u • v) = u • embedSphere m k v := by
  have hsmul : ∀ (d : ℕ) (w : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1),
      ((u • w : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) : EuclideanSpace ℝ (Fin d)) =
        ((u : ℤ) : ℝ) • (w : EuclideanSpace ℝ (Fin d)) := by
    intro d w
    obtain rfl | rfl := Int.units_eq_one_or u <;> simp
  apply Subtype.ext (WithLp.ofLp_injective 2 _)
  ext i
  change WithLp.ofLp ((embedSphere m k (u • v) :
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + k + 1))) 1) :
      EuclideanSpace ℝ (Fin (m + k + 1))) i =
    WithLp.ofLp (((u • embedSphere m k v :
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + k + 1))) 1) :
      EuclideanSpace ℝ (Fin (m + k + 1)))) i
  rw [hsmul (m + k + 1) (embedSphere m k v)]
  simp only [embedSphere, ContinuousMap.coe_mk, Function.comp_apply, WithLp.ofLp_toLp,
    WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hsmul (m + 1) v]
  rcases (sumFinEquiv m k).symm i with a | a <;> simp

private lemma stabilizeRealRankOneProj_projOfUnitVec (m k : ℕ)
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    stabilizeRealRankOneProj m k (projOfUnitVec v) = projOfUnitVec (embedSphere m k v) := by
  apply RealRankOneProj.ext
  ext i j
  rw [stabilizeRealRankOneProj_mat, projOfUnitVec_mat]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, embedSphere, ContinuousMap.coe_mk]
  rcases hi : (sumFinEquiv m k).symm i with a | a <;>
    rcases hj : (sumFinEquiv m k).symm j with b | b <;>
    simp [hi, hj, Matrix.vecMulVec_apply]

/-- Stabilization preserves the monodromy parity sign `ℤˣ`. -/
theorem realProjMonodromySign_stabilize (m k : ℕ) (P : C(Circle, RealRankOneProj (m + 1))) :
    realProjMonodromySign (m + k) (ContinuousMap.FreeHomotopySet.mk
        (ContinuousMap.comp ⟨realRankOneProjHomeomorphRealProjective (m + k),
          (realRankOneProjHomeomorphRealProjective (m + k)).continuous⟩
          ((stabilizeRealRankOneProj m k).comp P))) =
      realProjMonodromySign m (ContinuousMap.FreeHomotopySet.mk
        (ContinuousMap.comp ⟨realRankOneProjHomeomorphRealProjective m,
          (realRankOneProjHomeomorphRealProjective m).continuous⟩ P)) := by
  rw [realProjMonodromySign_mk, realProjMonodromySign_mk]
  let γ : C(Circle, TauCeti.RealProjectiveSpace m) :=
    ContinuousMap.comp ⟨realRankOneProjHomeomorphRealProjective m,
      (realRankOneProjHomeomorphRealProjective m).continuous⟩ P
  let γ' : C(Circle, TauCeti.RealProjectiveSpace (m + k)) :=
    ContinuousMap.comp ⟨realRankOneProjHomeomorphRealProjective (m + k),
      (realRankOneProjHomeomorphRealProjective (m + k)).continuous⟩
      ((stabilizeRealRankOneProj m k).comp P)
  obtain ⟨e, he⟩ := TauCeti.RealProjectiveSpace.mk_surjective m (γ 1)
  let p := TauCeti.RealProjectiveSpace.isCoveringMap_mk m
  have hγ0 : (γ.comp TauCeti.unitToCircle) 0 = TauCeti.RealProjectiveSpace.mk m e := by
    simp [he]
  let Γ := p.liftPath (γ.comp TauCeti.unitToCircle) e hγ0
  let Γ' : C(unitInterval, Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + k + 1))) 1) :=
    (embedSphere m k).comp Γ
  have hcompat (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
      TauCeti.RealProjectiveSpace.mk (m + k) (embedSphere m k x) =
        realRankOneProjHomeomorphRealProjective (m + k)
          (stabilizeRealRankOneProj m k (projOfUnitVec x)) := by
    rw [stabilizeRealRankOneProj_projOfUnitVec,
      realRankOneProjHomeomorphRealProjective_projOfUnitVec]
  have he' : TauCeti.RealProjectiveSpace.mk (m + k) (embedSphere m k e) = γ' 1 := by
    rw [hcompat]
    have hP1 : P 1 = projOfUnitVec e := by
      simpa [γ, realRankOneProjHomeomorphRealProjective] using
        (congrArg (realProjectiveHomeomorphRealRankOneProj m) he).symm
    simp [γ', hP1]
  have hΓ' : TauCeti.RealProjectiveSpace.mk (m + k) ∘ Γ' = γ'.comp TauCeti.unitToCircle := by
    ext t
    have hGt := congrFun (p.liftPath_lifts (γ.comp TauCeti.unitToCircle) e hγ0) t
    change TauCeti.RealProjectiveSpace.mk m (Γ t) = γ (TauCeti.unitToCircle t) at hGt
    have hPt : P (TauCeti.unitToCircle t) = projOfUnitVec (Γ t) := by
      have h1 := congrArg (realProjectiveHomeomorphRealRankOneProj m) hGt
      simp only [realProjectiveHomeomorphRealRankOneProj_mk, γ, ContinuousMap.comp_apply,
        ContinuousMap.coe_mk, realRankOneProjHomeomorphRealProjective,
        Homeomorph.apply_symm_apply] at h1
      exact h1.symm
    simpa [Γ', γ', hcompat] using congrArg
      (fun M ↦ realRankOneProjHomeomorphRealProjective (m + k) (stabilizeRealRankOneProj m k M))
      hPt.symm
  have hΓ'0 : Γ' 0 = embedSphere m k e := by
    simp [Γ', Γ, p.liftPath_zero]
  have hmon1 := loopMonodromySign_eq_iff γ he Γ (p.liftPath_lifts _ _ _) (p.liftPath_zero _ _ _)
  have hmon2 := loopMonodromySign_eq_iff γ' he' Γ' hΓ' hΓ'0
  have hΓ'1 : Γ' 1 = loopMonodromySign m γ • embedSphere m k e := by
    change embedSphere m k (Γ 1) = _
    rw [hmon1, embedSphere_smul]
  rw [hΓ'1] at hmon2
  exact IsCancelSMul.right_cancel _ _ (embedSphere m k e) hmon2.symm

/-- **Fragile phase collapse (`main.tex:895–896`)**: under stabilization by `k ≥ 1` unoccupied
bands, the `2`-band invariant `n : ℤ` collapses to its parity `(-1) ^ n ∈ ℤˣ`. -/
theorem stabilize_freeHomotopySet_two {k : ℕ} (hk : 1 ≤ k)
    (q : ContinuousMap.FreeHomotopySet Circle (RealRankOneProj 2)) :
    freeHomotopySetRealRankOneProjEquivUnits (by omega : 2 ≤ 1 + k)
        (ContinuousMap.FreeHomotopySet.mapRight (stabilizeRealRankOneProj 1 k) q) =
      if Even (freeHomotopySetRealRankOneProjTwoEquivInt q) then (1 : ℤˣ) else (-1 : ℤˣ) := by
  induction q using ContinuousMap.FreeHomotopySet.ind with
  | h P =>
    set n := freeHomotopySetRealRankOneProjTwoEquivInt (ContinuousMap.FreeHomotopySet.mk P)
    have hhom : (ContinuousMap.comp ⟨realRankOneProjTwoHomeomorphCircle,
        realRankOneProjTwoHomeomorphCircle.continuous⟩ P).Homotopic
        (Circle.zpowContinuousMap n) := by
      change (ContinuousMap.comp ⟨realRankOneProjTwoHomeomorphCircle,
        realRankOneProjTwoHomeomorphCircle.continuous⟩ P).Homotopic
        (Circle.zpowContinuousMap (ContinuousMap.comp ⟨realRankOneProjTwoHomeomorphCircle,
          realRankOneProjTwoHomeomorphCircle.continuous⟩ P).circleDegree)
      exact ContinuousMap.homotopic_zpowContinuousMap_circleDegree _
    have hP_hom : P.Homotopic (ContinuousMap.comp ⟨realRankOneProjTwoHomeomorphCircle.symm,
        realRankOneProjTwoHomeomorphCircle.symm.continuous⟩ (Circle.zpowContinuousMap n)) := by
      obtain ⟨H⟩ := hhom
      refine ⟨⟨⟨fun p ↦ realRankOneProjTwoHomeomorphCircle.symm (H p),
        realRankOneProjTwoHomeomorphCircle.symm.continuous.comp H.continuous⟩, ?_, ?_⟩⟩
      · intro z; simp [H.apply_zero]
      · intro z; simp [H.apply_one]
    rw [ContinuousMap.FreeHomotopySet.mapRight_mk, freeHomotopySetRealRankOneProjEquivUnits_mk,
      realProjMonodromySign_stabilize]
    have hstab_eq : ContinuousMap.FreeHomotopySet.mk
        (ContinuousMap.comp ⟨realRankOneProjHomeomorphRealProjective 1,
          (realRankOneProjHomeomorphRealProjective 1).continuous⟩ P) =
        ContinuousMap.FreeHomotopySet.mk
          (ContinuousMap.comp ⟨TauCeti.RealProjectiveSpace.Line.homeomorphCircle.symm,
            TauCeti.RealProjectiveSpace.Line.homeomorphCircle.symm.continuous⟩
            (Circle.zpowContinuousMap n)) := by
      rw [ContinuousMap.FreeHomotopySet.mk_eq_mk_iff]
      obtain ⟨K⟩ := hP_hom
      refine ⟨⟨⟨fun ts ↦ realRankOneProjHomeomorphRealProjective 1 (K ts),
        (realRankOneProjHomeomorphRealProjective 1).continuous.comp K.continuous⟩, ?_, ?_⟩⟩
      · intro z; simp [K.apply_zero]
      · intro z
        simp only [ContinuousMap.coe_mk, K.apply_one, ContinuousMap.comp_apply]
        simp [realRankOneProjTwoHomeomorphCircle]
    rw [hstab_eq]
    exact realProjMonodromySign_one_symm_zpow n

/-- Explicit witness of fragile collapse: `realXZLoop 0` and `realXZLoop 2` represent distinct
`2`-band phases (`0 ≠ -2`) that become freely homotopic upon adding `k ≥ 1` trivial bands. -/
theorem stabilize_realXZLoop_collapses_same_parity {k : ℕ} (hk : 1 ≤ k) :
    freeHomotopySetRealRankOneProjTwoEquivInt
        (ContinuousMap.FreeHomotopySet.mk (groundStateProjRealXZLoop 0)) ≠
      freeHomotopySetRealRankOneProjTwoEquivInt
        (ContinuousMap.FreeHomotopySet.mk (groundStateProjRealXZLoop 2)) ∧
      ((stabilizeRealRankOneProj 1 k).comp (groundStateProjRealXZLoop 0)).Homotopic
        ((stabilizeRealRankOneProj 1 k).comp (groundStateProjRealXZLoop 2)) := by
  rw [freeHomotopySetRealRankOneProjTwoEquivInt_realXZLoop,
    freeHomotopySetRealRankOneProjTwoEquivInt_realXZLoop]
  refine ⟨by norm_num, ?_⟩
  rw [← ContinuousMap.FreeHomotopySet.mk_eq_mk_iff]
  apply (freeHomotopySetRealRankOneProjEquivUnits (by omega : 2 ≤ 1 + k)).injective
  have h0 := stabilize_freeHomotopySet_two hk
    (ContinuousMap.FreeHomotopySet.mk (groundStateProjRealXZLoop 0))
  have h2 := stabilize_freeHomotopySet_two hk
    (ContinuousMap.FreeHomotopySet.mk (groundStateProjRealXZLoop 2))
  simp only [ContinuousMap.FreeHomotopySet.mapRight_mk,
    freeHomotopySetRealRankOneProjTwoEquivInt_realXZLoop] at h0 h2
  rw [h0, h2]
  simp [show Even (0 : ℤ) from ⟨0, rfl⟩, show Even (-2 : ℤ) from ⟨-1, rfl⟩]

end Papers.arxiv_2212_07529
