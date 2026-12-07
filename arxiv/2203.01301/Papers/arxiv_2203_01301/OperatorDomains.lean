module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos Cabrelli, Ursula Molter, Daniel
   Suárez, "Frames of iterations and vector-valued model spaces", arXiv:2203.01301,
   https://arxiv.org/abs/2203.01301. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_01301.MatrixCoronaFrame
public import Papers.arxiv_2203_01301.BilateralOrbits

/-!
# Densely Defined Matrix Operators and Explicit Model-Space Orbit Formulas

This module formalizes the densely defined matrix Toeplitz and multiplication operators together
with the explicit co-analytic mode formula and minimality characterization from *Frames of
iterations and vector-valued model spaces* by Carlos Cabrelli, Ursula Molter, and Daniel Suárez
(`arXiv:2203.01301v3`):

1. **Densely defined matrix Toeplitz operator $T_G$ on $D_G$** (Subsection 2.1, `main.tex`
   lines 336–360):
   - `toeplitzDomain` ($D_G = \{\vec{h} \in (H^2)^k : G\vec{h} \in (L^2)^m\}$), density of $D_G$
     via $(H^\infty)^k \subset D_G$ (`finHInftySubmodule_le_toeplitzDomain`,
     `dense_toeplitzDomain`), and the linear operator `l2MatrixToeplitz` ($T_G \vec{h} =
     P_{(H^2)^m}(G\vec{h})$);
   - formal adjoint identity $\langle T_G \vec{h}, \vec{f} \rangle = \langle \vec{h}, T_{G^*}
     \vec{f} \rangle$ for $\vec{h} \in D_G$ and $\vec{f} \in D_{G^*}$ (`inner_l2MatrixToeplitz`);
   - characterization of boundedness of $T_G$ on $D_G$ (and on $(H^\infty)^k$) by $G \in
     (L^\infty)^{m \times k}$ (`l2MatrixToeplitz_bounded_iff_mem_lInfty`,
     `l2MatrixToeplitz_bounded_on_finHInfty_iff_mem_lInfty`).
2. **Densely defined matrix multiplication operator $M_G$ on $(L^\infty)^k$** (Subsection 3.1,
   `main.tex` lines 1004–1011):
   - `l2MatrixMulOp` ($M_G : (L^\infty)^k \subset (L^2)^k \to (L^2)^m$), linearity, formal
     adjoint identity $\langle M_G \vec{h}, \vec{f} \rangle = \langle \vec{h}, M_{G^*} \vec{f}
     \rangle$ (`inner_l2MatrixMulOp`), and boundedness iff $G \in (L^\infty)^{m \times k}$
     (`l2MatrixMulOp_bounded_iff_mem_lInfty`).
3. **Co-analytic constant-mode action and minimality equivalence** (Subsection 2.1, `main.tex`
   lines 633–635 and 669):
   - Example 2.9 (`exx1`): full `↔` minimality equivalence (`scalarModelSpace_orbit_minimal_iff`);
   - Example 2.10 (`exx2`): co-analytic Toeplitz action $T_{\bar{b}} e_0 = \overline{b(0)} e_0$
     (`toeplitz_star_hardyBasis_zero`).
-/

public section

noncomputable section

namespace Papers.arxiv_2203_01301

open MeasureTheory Complex TauCeti InnerProductSpace Filter Set Topology ContinuousLinearMap
open scoped ENNReal NNReal ComplexConjugate Matrix lp

/-! ### Section 1: Characterization of $(H^\infty)^m$ and Densely Defined Toeplitz Operators -/

private lemma finHardyShift_pow_apply {m : ℕ} (n : ℕ) (x : FinHardySpace m) (i : Fin m) :
    ((finHardyShift m ^ n) x) i = (TauCeti.hardyShift ^ n) (x i) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have h1 : (finHardyShift m ^ (k + 1)) x = finHardyShift m ((finHardyShift m ^ k) x) := by
      rw [pow_succ']; rfl
    have h2 : (TauCeti.hardyShift ^ (k + 1)) (x i) =
        TauCeti.hardyShift ((TauCeti.hardyShift ^ k) (x i)) := by rw [pow_succ']; rfl
    rw [h1, h2, vecUnilateralShift_apply, ih]

private lemma isRigidMatrix_zero (m : ℕ) : IsRigidMatrix (0 : HInftyMatrix m m) := by
  rw [isRigidMatrix_iff]
  refine ⟨0, mul_zero 0, Matrix.conjTranspose_zero, ?_⟩
  filter_upwards [Lp.coeFn_zero ℂ ∞ (AddCircle.haarAddCircle (T := 1))] with t ht
  refine Matrix.ext fun i j ↦ ?_
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, evalHInftyMatrixCircle_apply,
    Matrix.zero_apply, Subalgebra.coe_zero, ht, Pi.zero_apply, star_zero, mul_zero,
    Finset.sum_const_zero]

private lemma mem_vecModelSpace_zero {m : ℕ} (u : FinHardySpace m) :
    u ∈ vecModelSpace (0 : HInftyMatrix m m) := by
  rw [vecModelSpace_eq_ker_matrixToeplitzStar, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  refine lp.ext (funext fun j ↦ ?_)
  rw [matrixToeplitzStar_apply, lp.coeFn_zero, Pi.zero_apply]
  exact Finset.sum_eq_zero fun i _ ↦ by
    simp only [Matrix.zero_apply, Subalgebra.coe_zero, star_zero, map_zero, zero_apply]

private lemma mem_finHInftySubmodule_of_forall_toeplitz {m : ℕ} {h : FinHardySpace m}
    (ha : ∀ i : Fin m, ∃ a : TauCeti.hardyMultiplierAlgebra,
      h i = TauCeti.toeplitz a.1 (TauCeti.hardyBasis 0)) :
    h ∈ finHInftySubmodule m := by
  choose a ha using ha
  let F : HInftyMatrix m 1 := Matrix.of fun i _ ↦ a i
  have hcol : h = hInftyMatrixCol F 0 :=
    lp.ext (funext fun i ↦ by rw [hInftyMatrixCol_apply, ha i]; rfl)
  rw [hcol]
  have hmem := (vecSymbolToeplitzStar_bounded_on_vecModelSpace_iff (isRigidMatrix_zero m)
    (hInftyMatrixCol F 0)).mp
    ⟨‖matrixToeplitzStar F‖, norm_nonneg (matrixToeplitzStar F), fun u hu _ ↦ by
      rw [vecSymbolToeplitzStar_eq_matrixToeplitzStar F (hInftyMatrixCol F 0)
        (fun i ↦ hInftyMatrixCol_apply F 0 i) hu]
      exact (lp.norm_apply_le_norm two_ne_zero (matrixToeplitzStar F u) 0).trans
        ((matrixToeplitzStar F).le_opNorm u)⟩
  rcases Submodule.mem_sup.mp hmem with ⟨f, hf, w, ⟨y, hy⟩, hsum⟩
  have hw0 : w = 0 := by
    refine lp.ext (funext fun i ↦ ?_)
    have hyi : (matrixToeplitz (0 : HInftyMatrix m m) y) i = w i :=
      congrArg (fun x : FinHardySpace m ↦ x i) hy
    rw [← hyi, matrixToeplitz_apply, lp.coeFn_zero, Pi.zero_apply]
    exact Finset.sum_eq_zero fun j _ ↦ by simp
  rwa [← hsum, hw0, add_zero]

private lemma forall_toeplitz_of_mem_finHInftySubmodule {m : ℕ} {h : FinHardySpace m}
    (hh : h ∈ finHInftySubmodule m) (i : Fin m) :
    ∃ a : TauCeti.hardyMultiplierAlgebra, h i = TauCeti.toeplitz a.1 (TauCeti.hardyBasis 0) := by
  obtain ⟨C, _, hbound⟩ := (vecSymbolToeplitzStar_bounded_on_vecModelSpace_iff
    (isRigidMatrix_zero m) h).mpr (Submodule.mem_sup_left hh)
  let dLin : finHInftySubmodule m →ₗ[ℂ] TauCeti.HardySpace :=
    { toFun := fun u ↦ vecSymbolToeplitzStar h u.1
      map_add' := fun u v ↦ vecSymbolToeplitzStar_add_right h u.2 v.2
      map_smul' := fun c u ↦ by
        rw [RingHom.id_apply]; exact vecSymbolToeplitzStar_smul_right h c u.2 }
  let dCLM : finHInftySubmodule m →L[ℂ] TauCeti.HardySpace :=
    dLin.mkContinuous C fun u ↦ hbound u.1 u.2 (mem_vecModelSpace_zero u.1)
  have hdense : Dense (finHInftySubmodule m : Set (FinHardySpace m)) :=
    Dense.mono (finPolynomialSubmodule_le_finHInftySubmodule m) (dense_finPolynomialSubmodule m)
  have hrange : DenseRange (finHInftySubmodule m).subtypeL := by
    change Dense (Set.range Subtype.val); rw [Subtype.range_coe]; exact hdense
  let T : FinHardySpace m →L[ℂ] TauCeti.HardySpace :=
    dCLM.extend (finHInftySubmodule m).subtypeL
  have hT_on (u : FinHardySpace m) (hu : u ∈ finHInftySubmodule m) :
      T u = vecSymbolToeplitzStar h u :=
    dCLM.extend_eq hrange isometry_subtype_coe.isUniformInducing ⟨u, hu⟩
  have hT_repr (u : FinHardySpace m) (n : ℕ) :
      TauCeti.hardyBasis.repr (T u) n = ⟪(finHardyShift m ^ n) h, u⟫_ℂ := by
    let φ₁ : FinHardySpace m →L[ℂ] ℂ := (scalarHardyCoeffCLM n).comp T
    let φ₂ : FinHardySpace m →L[ℂ] ℂ := innerSL ℂ ((finHardyShift m ^ n) h)
    have hEqOn : Set.EqOn φ₁ φ₂ (finHInftySubmodule m : Set (FinHardySpace m)) := fun v hv ↦ by
      simp only [φ₁, φ₂, ContinuousLinearMap.comp_apply, scalarHardyCoeffCLM_apply,
        innerSL_apply_apply]
      rw [hT_on v hv, hardyBasis_repr_vecSymbolToeplitzStar h hv n]
    have hclm : φ₁ = φ₂ := by
      have hcl : closure (finHInftySubmodule m : Set (FinHardySpace m)) = Set.univ :=
        hdense.closure_eq
      ext1 v
      exact (hEqOn.closure φ₁.continuous φ₂.continuous) (hcl ▸ Set.mem_univ v)
    simpa only [φ₁, φ₂, ContinuousLinearMap.comp_apply, scalarHardyCoeffCLM_apply,
      innerSL_apply_apply] using DFunLike.congr_fun hclm u
  let Ti : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace :=
    T.comp (lp.singleContinuousLinearMap ℂ (fun _ : Fin m ↦ TauCeti.HardySpace) 2 i)
  have hTi_adj (n : ℕ) : Ti.adjoint (TauCeti.hardyBasis n) = (TauCeti.hardyShift ^ n) (h i) := by
    apply ext_inner_right ℂ; intro y
    rw [ContinuousLinearMap.adjoint_inner_left, ← HilbertBasis.repr_apply_apply]
    change TauCeti.hardyBasis.repr
      (T (lp.singleContinuousLinearMap ℂ (fun _ : Fin m ↦ TauCeti.HardySpace) 2 i y)) n = _
    rw [hT_repr, lp.singleContinuousLinearMap_apply, lp.inner_single_right,
      finHardyShift_pow_apply]
  have hcomm : Commute Ti.adjoint (TauCeti.toeplitz (fourierLp (T := 1) ∞ 1)) := by
    rw [commute_iff_eq]
    refine ContinuousLinearMap.ext_on
      (Submodule.dense_iff_topologicalClosure_eq_top.mpr TauCeti.hardyBasis.dense_span) ?_
    rintro _ ⟨n, rfl⟩
    change Ti.adjoint (TauCeti.toeplitz (fourierLp (T := 1) ∞ 1) (TauCeti.hardyBasis n)) =
      TauCeti.toeplitz (fourierLp (T := 1) ∞ 1) (Ti.adjoint (TauCeti.hardyBasis n))
    rw [← TauCeti.hardyShift_def, TauCeti.hardyShift_hardyBasis, hTi_adj, hTi_adj, pow_succ']
    rfl
  obtain ⟨a, ha, _⟩ := (TauCeti.existsUnique_toeplitz_eq_iff_commute Ti.adjoint).mpr hcomm
  refine ⟨a, ?_⟩
  have h0 :=
    congrArg (fun S : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace ↦ S (TauCeti.hardyBasis 0)) ha
  simpa only [hTi_adj 0, pow_zero, one_apply_eq_self] using h0.symm

/-- Membership in the bounded analytic vector space $(H^\infty)^m \subset (H^2)^m$ holds if and
only if each coordinate is $T_{a_i} e_0$ for some $a_i \in H^\infty(\mathbb{T})$. -/
theorem mem_finHInftySubmodule_iff {m : ℕ} {h : FinHardySpace m} :
    h ∈ finHInftySubmodule m ↔
      ∀ i : Fin m, ∃ a : TauCeti.hardyMultiplierAlgebra,
        h i = TauCeti.toeplitz a.1 (TauCeti.hardyBasis 0) :=
  ⟨forall_toeplitz_of_mem_finHInftySubmodule, mem_finHInftySubmodule_of_forall_toeplitz⟩

private lemma coeFn_sum_circleL2 {ι : Type*} (s : Finset ι) (f : ι → CircleL2) :
    ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
      ((∑ j ∈ s, f j : CircleL2) : UnitAddCircle → ℂ) t =
        ∑ j ∈ s, (f j : UnitAddCircle → ℂ) t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℂ 2 (AddCircle.haarAddCircle (T := 1))] with t ht
    rw [Finset.sum_empty, Finset.sum_empty, ht, Pi.zero_apply]
  | insert a s ha ih =>
    filter_upwards [Lp.coeFn_add (f a) (∑ j ∈ s, f j), ih] with t hadd hsum
    rw [Finset.sum_insert ha, hadd, Pi.add_apply, hsum, Finset.sum_insert ha]

private lemma memLp_finset_sum_circle {ι : Type*} (s : Finset ι)
    (f : ι → UnitAddCircle → ℂ)
    (hf : ∀ j ∈ s, MemLp (f j) 2 (AddCircle.haarAddCircle (T := 1))) :
    MemLp (fun t : UnitAddCircle ↦ ∑ j ∈ s, f j t) 2 (AddCircle.haarAddCircle (T := 1)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty, ← Pi.zero_def] using
      (MemLp.zero : MemLp (0 : UnitAddCircle → ℂ) 2 (AddCircle.haarAddCircle (T := 1)))
  | insert a s ha ih =>
    have hsum : (fun t : UnitAddCircle ↦ ∑ j ∈ insert a s, f j t) =
        f a + fun t : UnitAddCircle ↦ ∑ j ∈ s, f j t := by
      ext t; simp [Finset.sum_insert ha]
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma finHardy_ae_add {k : ℕ} (h₁ h₂ : FinHardySpace k) (j : Fin k) :
    (((h₁ + h₂) j : CircleL2) : UnitAddCircle → ℂ) =ᵐ[AddCircle.haarAddCircle (T := 1)]
      fun t ↦ ((h₁ j : CircleL2) : UnitAddCircle → ℂ) t +
        ((h₂ j : CircleL2) : UnitAddCircle → ℂ) t := by
  have hadd : ((h₁ + h₂) j : CircleL2) = (h₁ j : CircleL2) + (h₂ j : CircleL2) := by
    rw [lp.coeFn_add, Pi.add_apply]; rfl
  rw [hadd]
  filter_upwards [Lp.coeFn_add (h₁ j : CircleL2) (h₂ j : CircleL2)] with t ht
  rw [ht, Pi.add_apply]

private lemma finHardy_ae_smul {k : ℕ} (c : ℂ) (h : FinHardySpace k) (j : Fin k) :
    (((c • h) j : CircleL2) : UnitAddCircle → ℂ) =ᵐ[AddCircle.haarAddCircle (T := 1)]
      fun t ↦ c * ((h j : CircleL2) : UnitAddCircle → ℂ) t := by
  have hsm : ((c • h) j : CircleL2) = c • (h j : CircleL2) := by
    rw [lp.coeFn_smul, Pi.smul_apply]; rfl
  rw [hsm]
  filter_upwards [Lp.coeFn_smul c (h j : CircleL2)] with t ht
  rw [ht, Pi.smul_apply, smul_eq_mul]

/-- The natural domain $D_G = \{\vec{h} \in (H^2)^k : G\vec{h} \in (L^2)^m\}$ of the matrix
Toeplitz operator $T_G$ associated with $G \in (L^2)^{m \times k}$. -/
def toeplitzDomain {m k : ℕ} (G : L2Matrix m k) : Submodule ℂ (FinHardySpace k) where
  carrier := {h : FinHardySpace k | ∀ i : Fin m, MemLp
    (fun t : UnitAddCircle ↦
      ∑ j : Fin k, (G i j : UnitAddCircle → ℂ) t * ((h j : CircleL2) : UnitAddCircle → ℂ) t)
    2 (AddCircle.haarAddCircle (T := 1))}
  zero_mem' i := by
    have hae : (0 : UnitAddCircle → ℂ) =ᵐ[AddCircle.haarAddCircle (T := 1)]
        fun t : UnitAddCircle ↦ ∑ j : Fin k,
          (G i j : UnitAddCircle → ℂ) t * (((0 : FinHardySpace k) j : CircleL2) :
            UnitAddCircle → ℂ) t := by
      filter_upwards [Lp.coeFn_zero ℂ 2 (AddCircle.haarAddCircle (T := 1))] with t ht
      rw [Pi.zero_apply]; symm
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hj0 : (((0 : FinHardySpace k) j : CircleL2) : UnitAddCircle → ℂ) t = 0 := by
        change ((0 : CircleL2) : UnitAddCircle → ℂ) t = 0; rw [ht, Pi.zero_apply]
      rw [hj0, mul_zero]
    exact (MemLp.zero : MemLp (0 : UnitAddCircle → ℂ) 2 _).ae_eq hae
  add_mem' {h₁ h₂} hh₁ hh₂ i := by
    have hae : ((fun t : UnitAddCircle ↦ ∑ j : Fin k,
          (G i j : UnitAddCircle → ℂ) t * ((h₁ j : CircleL2) : UnitAddCircle → ℂ) t) +
        (fun t : UnitAddCircle ↦ ∑ j : Fin k,
          (G i j : UnitAddCircle → ℂ) t * ((h₂ j : CircleL2) : UnitAddCircle → ℂ) t))
        =ᵐ[AddCircle.haarAddCircle (T := 1)]
        fun t : UnitAddCircle ↦ ∑ j : Fin k,
          (G i j : UnitAddCircle → ℂ) t * (((h₁ + h₂) j : CircleL2) : UnitAddCircle → ℂ) t := by
      filter_upwards [eventually_all.mpr (finHardy_ae_add h₁ h₂)] with t ht
      simp only [Pi.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [ht j, mul_add]
    exact ((hh₁ i).add (hh₂ i)).ae_eq hae
  smul_mem' c {h} hh i := by
    have hae : (c • fun t : UnitAddCircle ↦ ∑ j : Fin k,
          (G i j : UnitAddCircle → ℂ) t * ((h j : CircleL2) : UnitAddCircle → ℂ) t)
        =ᵐ[AddCircle.haarAddCircle (T := 1)]
        fun t : UnitAddCircle ↦ ∑ j : Fin k,
          (G i j : UnitAddCircle → ℂ) t * (((c • h) j : CircleL2) : UnitAddCircle → ℂ) t := by
      filter_upwards [eventually_all.mpr (finHardy_ae_smul c h)] with t ht
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [ht j, mul_left_comm]
    exact ((hh i).const_smul c).ae_eq hae

theorem toeplitzDomain_def {m k : ℕ} (G : L2Matrix m k) :
    (toeplitzDomain G : Set (FinHardySpace k)) =
      {h : FinHardySpace k | ∀ i : Fin m, MemLp
        (fun t : UnitAddCircle ↦
          ∑ j : Fin k, (G i j : UnitAddCircle → ℂ) t * ((h j : CircleL2) : UnitAddCircle → ℂ) t)
        2 (AddCircle.haarAddCircle (T := 1))} := by rfl

@[simp]
theorem mem_toeplitzDomain_iff {m k : ℕ} {G : L2Matrix m k} {h : FinHardySpace k} :
    h ∈ toeplitzDomain G ↔
      ∀ i : Fin m, MemLp
        (fun t : UnitAddCircle ↦
          ∑ j : Fin k, (G i j : UnitAddCircle → ℂ) t * ((h j : CircleL2) : UnitAddCircle → ℂ) t)
        2 (AddCircle.haarAddCircle (T := 1)) := by rfl

/-- The bounded analytic subspace $(H^\infty)^k$ is contained in $D_G$ for every
$G \in (L^2)^{m \times k}$. -/
theorem finHInftySubmodule_le_toeplitzDomain {m k : ℕ} (G : L2Matrix m k) :
    finHInftySubmodule k ≤ toeplitzDomain G := by
  intro h hh
  choose a ha using (mem_finHInftySubmodule_iff.mp hh)
  rw [mem_toeplitzDomain_iff]
  intro i
  refine memLp_finset_sum_circle Finset.univ _ fun j _ ↦ ?_
  have hae : (MeasureTheory.Lp.multiplicationOperator (a j).1 (G i j) : UnitAddCircle → ℂ)
      =ᵐ[AddCircle.haarAddCircle (T := 1)]
      fun t : UnitAddCircle ↦
        (G i j : UnitAddCircle → ℂ) t * ((h j : CircleL2) : UnitAddCircle → ℂ) t := by
    have hj_eq : (h j : CircleL2) = scalarLInftyToL2 (a j).1 := by
      rw [ha j, TauCeti.coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra (a j).2,
        MeasureTheory.Lp.multiplicationOperator_apply, scalarLInftyToL2_def,
        MeasureTheory.Lp.multiplicationOperator_apply, TauCeti.coe_hardyBasis, Nat.cast_zero]
    filter_upwards [MeasureTheory.Lp.multiplicationOperator_ae (a j).1 (G i j),
      scalarLInftyToL2_ae (a j).1] with t hmul hsc
    rw [hmul, smul_eq_mul, mul_comm, hj_eq, hsc]
  exact (Lp.memLp (MeasureTheory.Lp.multiplicationOperator (a j).1 (G i j))).ae_eq hae

/-- For every $G \in (L^2)^{m \times k}$, $D_G$ is dense in $(H^2)^k$. -/
theorem dense_toeplitzDomain {m k : ℕ} (G : L2Matrix m k) :
    Dense (toeplitzDomain G : Set (FinHardySpace k)) :=
  Dense.mono
    ((finPolynomialSubmodule_le_finHInftySubmodule k).trans
      (finHInftySubmodule_le_toeplitzDomain G))
    (dense_finPolynomialSubmodule k)

private noncomputable def toeplitzRowL2 {m k : ℕ} (G : L2Matrix m k)
    (h : toeplitzDomain G) (i : Fin m) : CircleL2 :=
  ((mem_toeplitzDomain_iff.mp h.2) i).toLp
    (fun t : UnitAddCircle ↦
      ∑ j : Fin k, (G i j : UnitAddCircle → ℂ) t * ((h.1 j : CircleL2) : UnitAddCircle → ℂ) t)

private lemma toeplitzRowL2_ae {m k : ℕ} (G : L2Matrix m k)
    (h : toeplitzDomain G) (i : Fin m) :
    (toeplitzRowL2 G h i : UnitAddCircle → ℂ) =ᵐ[AddCircle.haarAddCircle (T := 1)]
      fun t : UnitAddCircle ↦
        ∑ j : Fin k, (G i j : UnitAddCircle → ℂ) t * ((h.1 j : CircleL2) : UnitAddCircle → ℂ) t :=
  ((mem_toeplitzDomain_iff.mp h.2) i).coeFn_toLp

private lemma toeplitzRowL2_add {m k : ℕ} (G : L2Matrix m k)
    (h₁ h₂ : toeplitzDomain G) (i : Fin m) :
    toeplitzRowL2 G (h₁ + h₂) i = toeplitzRowL2 G h₁ i + toeplitzRowL2 G h₂ i := by
  apply Lp.ext
  have hvec : ∀ j : Fin k,
      ((((h₁.1 + h₂.1) j) : CircleL2) : UnitAddCircle → ℂ) =ᵐ[AddCircle.haarAddCircle (T := 1)]
        fun t ↦ (((h₁.1 j) : CircleL2) : UnitAddCircle → ℂ) t +
          (((h₂.1 j) : CircleL2) : UnitAddCircle → ℂ) t :=
    finHardy_ae_add h₁.1 h₂.1
  filter_upwards [toeplitzRowL2_ae G (h₁ + h₂) i,
    Lp.coeFn_add (toeplitzRowL2 G h₁ i) (toeplitzRowL2 G h₂ i),
    toeplitzRowL2_ae G h₁ i, toeplitzRowL2_ae G h₂ i,
    eventually_all.mpr hvec] with t h12 hadd h1 h2 hj
  rw [h12, hadd, Pi.add_apply, h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change (G i j : UnitAddCircle → ℂ) t * (((h₁.1 + h₂.1) j : CircleL2) : UnitAddCircle → ℂ) t = _
  rw [hj j, mul_add]

private lemma toeplitzRowL2_smul {m k : ℕ} (G : L2Matrix m k)
    (c : ℂ) (h : toeplitzDomain G) (i : Fin m) :
    toeplitzRowL2 G (c • h) i = c • toeplitzRowL2 G h i := by
  apply Lp.ext
  have hvec : ∀ j : Fin k,
      ((((c • h.1) j) : CircleL2) : UnitAddCircle → ℂ) =ᵐ[AddCircle.haarAddCircle (T := 1)]
        fun t ↦ c * (((h.1 j) : CircleL2) : UnitAddCircle → ℂ) t :=
    finHardy_ae_smul c h.1
  filter_upwards [toeplitzRowL2_ae G (c • h) i,
    Lp.coeFn_smul c (toeplitzRowL2 G h i), toeplitzRowL2_ae G h i,
    eventually_all.mpr hvec] with t hch hsm h1 hj
  rw [hch, hsm, Pi.smul_apply, smul_eq_mul, h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change (G i j : UnitAddCircle → ℂ) t * (((c • h.1) j : CircleL2) : UnitAddCircle → ℂ) t = _
  rw [hj j, mul_left_comm]

private lemma sum_singleCLM_apply {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : Fin m → E) (i : Fin m) :
    (∑ r : Fin m, lp.singleContinuousLinearMap ℂ (fun _ : Fin m ↦ E) 2 r (v r)) i = v i := by
  simp only [lp.coeFn_sum, Finset.sum_apply, lp.singleContinuousLinearMap_apply]
  rw [Finset.sum_eq_single i (fun r _ hr ↦ lp.single_apply_ne 2 r _ hr.symm)
    (fun hi ↦ absurd (Finset.mem_univ i) hi)]
  exact lp.single_apply_self 2 i _

/-- The densely defined matrix Toeplitz operator $T_G : D_G \to (H^2)^m$ given by
$T_G \vec{h} = P_{(H^2)^m}(G\vec{h})$. -/
noncomputable def l2MatrixToeplitz {m k : ℕ} (G : L2Matrix m k) :
    toeplitzDomain G →ₗ[ℂ] FinHardySpace m where
  toFun h := ∑ i : Fin m,
    lp.singleContinuousLinearMap ℂ (fun _ : Fin m ↦ TauCeti.HardySpace) 2 i
      (TauCeti.hardySubmodule.orthogonalProjectionOnto (toeplitzRowL2 G h i))
  map_add' h₁ h₂ := by
    refine lp.ext (funext fun i ↦ ?_)
    rw [lp.coeFn_add, Pi.add_apply, sum_singleCLM_apply, sum_singleCLM_apply,
      sum_singleCLM_apply, ← map_add, toeplitzRowL2_add]
  map_smul' c h := by
    rw [RingHom.id_apply]
    refine lp.ext (funext fun i ↦ ?_)
    rw [lp.coeFn_smul, Pi.smul_apply, sum_singleCLM_apply, sum_singleCLM_apply,
      ← map_smul, toeplitzRowL2_smul]

theorem l2MatrixToeplitz_def {m k : ℕ} (G : L2Matrix m k) (h : toeplitzDomain G) :
    l2MatrixToeplitz G h =
      ∑ i : Fin m, lp.singleContinuousLinearMap ℂ (fun _ : Fin m ↦ TauCeti.HardySpace) 2 i
        (TauCeti.hardySubmodule.orthogonalProjectionOnto
          (((mem_toeplitzDomain_iff.mp h.2) i).toLp _)) := by rfl

@[simp]
theorem l2MatrixToeplitz_apply {m k : ℕ} (G : L2Matrix m k)
    (h : toeplitzDomain G) (i : Fin m) :
    l2MatrixToeplitz G h i =
      TauCeti.hardySubmodule.orthogonalProjectionOnto
        (((mem_toeplitzDomain_iff.mp h.2) i).toLp _) :=
  sum_singleCLM_apply
    (fun r ↦ TauCeti.hardySubmodule.orthogonalProjectionOnto (toeplitzRowL2 G h r)) i

/-- The conjugate transpose $G^* = (\overline{G_{i,j}}) \in (L^2)^{k \times m}$ of
$G \in (L^2)^{m \times k}$. -/
def l2MatrixConjTranspose {m k : ℕ} (G : L2Matrix m k) : L2Matrix k m :=
  Matrix.of fun j i ↦ star (G i j)

@[simp]
theorem l2MatrixConjTranspose_apply {m k : ℕ} (G : L2Matrix m k) (j : Fin k) (i : Fin m) :
    l2MatrixConjTranspose G j i = star (G i j) := by rfl

private lemma inner_orthogonalProjectionOnto_hardy_right (u : CircleL2) (y : TauCeti.HardySpace) :
    ⟪TauCeti.hardySubmodule.orthogonalProjectionOnto u, y⟫_ℂ = ⟪u, (y : CircleL2)⟫_ℂ := by
  rw [Submodule.coe_inner, Submodule.coe_orthogonalProjectionOnto_apply,
    Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.mpr y.2]

private lemma integrable_star_mul_circleL2 (u v : CircleL2) :
    Integrable
      (fun t : UnitAddCircle ↦ star ((u : UnitAddCircle → ℂ) t) * (v : UnitAddCircle → ℂ) t)
      (AddCircle.haarAddCircle (T := 1)) := by
  have h :
      Integrable
        (fun t : UnitAddCircle ↦ ⟪(u : UnitAddCircle → ℂ) t, (v : UnitAddCircle → ℂ) t⟫_ℂ)
        (AddCircle.haarAddCircle (T := 1)) := L2.integrable_inner u v
  exact h.congr (Filter.Eventually.of_forall fun t ↦ by
    simp only [RCLike.inner_apply (𝕜 := ℂ), RCLike.star_def, mul_comm])

private lemma circleL2_inner_eq_integral (u v : CircleL2) :
    ⟪u, v⟫_ℂ = ∫ t : UnitAddCircle,
      star ((u : UnitAddCircle → ℂ) t) * (v : UnitAddCircle → ℂ) t
        ∂AddCircle.haarAddCircle (T := 1) := by
  rw [L2.inner_def (𝕜 := ℂ)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  simp only [RCLike.inner_apply (𝕜 := ℂ), RCLike.star_def, mul_comm]

private lemma sum_circleL2_inner_eq_integral {m : ℕ} (u v : Fin m → CircleL2) :
    (∑ i : Fin m, ⟪u i, v i⟫_ℂ) = ∫ t : UnitAddCircle,
      ∑ i : Fin m, star ((u i : UnitAddCircle → ℂ) t) * (v i : UnitAddCircle → ℂ) t
        ∂AddCircle.haarAddCircle (T := 1) := by
  simp_rw [circleL2_inner_eq_integral]
  exact (MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦
    integrable_star_mul_circleL2 (u i) (v i)).symm

/-- Formal adjoint relation $\langle T_G \vec{h}, \vec{f} \rangle_{(H^2)^m} =
\langle \vec{h}, T_{G^*} \vec{f} \rangle_{(H^2)^k}$ for $\vec{h} \in D_G$ and
$\vec{f} \in D_{G^*}$. -/
theorem inner_l2MatrixToeplitz {m k : ℕ} (G : L2Matrix m k)
    (h : toeplitzDomain G) (f : toeplitzDomain (l2MatrixConjTranspose G)) :
    ⟪l2MatrixToeplitz G h, (f : FinHardySpace m)⟫_ℂ =
      ⟪(h : FinHardySpace k), l2MatrixToeplitz (l2MatrixConjTranspose G) f⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum, tsum_fintype, tsum_fintype]
  have hlhs : (∑ i : Fin m, ⟪l2MatrixToeplitz G h i, (f : FinHardySpace m) i⟫_ℂ) =
      ∫ t : UnitAddCircle, ∑ i : Fin m, ∑ j : Fin k,
        star ((G i j : UnitAddCircle → ℂ) t) *
          star (((h.1 j : CircleL2) : UnitAddCircle → ℂ) t) *
            ((f.1 i : CircleL2) : UnitAddCircle → ℂ) t
        ∂AddCircle.haarAddCircle (T := 1) := by
    have hterm : (∑ i : Fin m, ⟪l2MatrixToeplitz G h i, (f : FinHardySpace m) i⟫_ℂ) =
        ∑ i : Fin m, ⟪toeplitzRowL2 G h i, (f.1 i : CircleL2)⟫_ℂ :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [l2MatrixToeplitz_apply]; exact inner_orthogonalProjectionOnto_hardy_right _ _
    rw [hterm, sum_circleL2_inner_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [eventually_all.mpr fun i : Fin m ↦ toeplitzRowL2_ae G h i] with t ht
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ht i, star_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [star_mul']
  have hrhs : (∑ j : Fin k, ⟪(h : FinHardySpace k) j,
        l2MatrixToeplitz (l2MatrixConjTranspose G) f j⟫_ℂ) =
      ∫ t : UnitAddCircle, ∑ j : Fin k, ∑ i : Fin m,
        star ((G i j : UnitAddCircle → ℂ) t) *
          star (((h.1 j : CircleL2) : UnitAddCircle → ℂ) t) *
            ((f.1 i : CircleL2) : UnitAddCircle → ℂ) t
        ∂AddCircle.haarAddCircle (T := 1) := by
    have hterm : (∑ j : Fin k, ⟪(h : FinHardySpace k) j,
          l2MatrixToeplitz (l2MatrixConjTranspose G) f j⟫_ℂ) =
        ∑ j : Fin k, ⟪(h.1 j : CircleL2), toeplitzRowL2 (l2MatrixConjTranspose G) f j⟫_ℂ :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [← inner_conj_symm, l2MatrixToeplitz_apply, inner_orthogonalProjectionOnto_hardy_right,
          inner_conj_symm]; rfl
    rw [hterm, sum_circleL2_inner_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [eventually_all.mpr fun j : Fin k ↦
        toeplitzRowL2_ae (l2MatrixConjTranspose G) f j,
      eventually_all.mpr fun j : Fin k ↦
        eventually_all.mpr fun i : Fin m ↦ Lp.coeFn_star (G i j)] with t ht hst
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ht j, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [l2MatrixConjTranspose_apply, hst j i, Pi.star_apply]
    ring
  rw [hlhs, hrhs]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ Finset.sum_comm)

/-- When $G \in (L^\infty)^{m \times k}$ represents an $L^2$ matrix symbol, $T_G$ on $D_G$ agrees
with the bounded operator `lInftyMatrixToeplitz`. -/
theorem l2MatrixToeplitz_eq_lInftyMatrixToeplitz {m k : ℕ}
    (G_inf : LInftyMatrix m k) (G : L2Matrix m k)
    (hG : ∀ (i : Fin m) (j : Fin k),
      (G_inf i j : UnitAddCircle → ℂ) =ᵐ[AddCircle.haarAddCircle (T := 1)]
        (G i j : UnitAddCircle → ℂ))
    (h : toeplitzDomain G) :
    l2MatrixToeplitz G h = lInftyMatrixToeplitz G_inf h.1 := by
  refine lp.ext (funext fun i ↦ ?_)
  rw [l2MatrixToeplitz_apply, lInftyMatrixToeplitz_apply]
  apply Subtype.ext
  have hcoe_sum :
      ((∑ j : Fin k, TauCeti.toeplitz (G_inf i j) (h.1 j) : TauCeti.HardySpace) : CircleL2) =
        ∑ j : Fin k, (TauCeti.toeplitz (G_inf i j) (h.1 j) : CircleL2) :=
    map_sum (Submodule.subtype TauCeti.hardySubmodule) _ _
  rw [Submodule.coe_orthogonalProjectionOnto_apply, hcoe_sum]
  have hterm (j : Fin k) :
      (TauCeti.toeplitz (G_inf i j) (h.1 j) : CircleL2) =
        TauCeti.hardySubmodule.starProjection
          (MeasureTheory.Lp.multiplicationOperator (G_inf i j) (h.1 j : CircleL2)) := by
    rw [TauCeti.coe_toeplitz_apply, MeasureTheory.Lp.multiplicationOperator_apply]
  simp_rw [hterm]
  rw [← map_sum]
  congr 1
  apply Lp.ext
  have hmul_ae : ∀ j : Fin k,
      (MeasureTheory.Lp.multiplicationOperator (G_inf i j) (h.1 j : CircleL2) :
        UnitAddCircle → ℂ) =ᵐ[AddCircle.haarAddCircle (T := 1)]
        fun t ↦ (G i j : UnitAddCircle → ℂ) t * ((h.1 j : CircleL2) : UnitAddCircle → ℂ) t :=
    fun j ↦ by
      filter_upwards [MeasureTheory.Lp.multiplicationOperator_ae (G_inf i j) (h.1 j : CircleL2),
        hG i j] with t hmul hg
      rw [hmul, smul_eq_mul, hg]
  filter_upwards [toeplitzRowL2_ae G h i,
    coeFn_sum_circleL2 Finset.univ
      (fun j : Fin k ↦ MeasureTheory.Lp.multiplicationOperator (G_inf i j) (h.1 j : CircleL2)),
    eventually_all.mpr hmul_ae] with t hto hsum hj
  change (toeplitzRowL2 G h i : UnitAddCircle → ℂ) t = _
  rw [hto, hsum]
  exact Finset.sum_congr rfl fun j _ ↦ (hj j).symm

private lemma toLp_two_mem_span_fourierBasis
    {q : C(UnitAddCircle, ℂ)} (hq : q ∈ Submodule.span ℂ (Set.range (fourier (T := 1)))) :
    ContinuousMap.toLp 2 (AddCircle.haarAddCircle (T := 1)) ℂ q ∈
      Submodule.span ℂ (Set.range (fourierBasis (T := 1))) := by
  induction hq using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨n, rfl⟩ := hx
    have hcoe : ContinuousMap.toLp 2 (AddCircle.haarAddCircle (T := 1)) ℂ (fourier (T := 1) n) =
        fourierBasis (T := 1) n := by rw [coe_fourierBasis]
    rw [hcoe]
    exact Submodule.subset_span ⟨n, rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add u v _ _ hu hv => rw [map_add]; exact Submodule.add_mem _ hu hv
  | smul c u _ hu => rw [map_smul]; exact Submodule.smul_mem _ c hu

private lemma memLp_top_of_bound_on_finHInfty {m k : ℕ} (G : L2Matrix m k)
    {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ (h : FinHardySpace k) (hh : h ∈ finHInftySubmodule k),
      ‖l2MatrixToeplitz G ⟨h, finHInftySubmodule_le_toeplitzDomain G hh⟩‖ ≤ C * ‖h‖)
    (i : Fin m) (j : Fin k) :
    MemLp (⇑(G i j)) ∞ (AddCircle.haarAddCircle (T := 1)) := by
  have htop : eLpNorm (⇑(G i j)) ∞ (AddCircle.haarAddCircle (T := 1)) ≤ ENNReal.ofReal C := by
    refine TauCeti.eLpNorm_top_le_of_forall_mem_span_fourier (p := 2) ENNReal.ofNat_ne_top
      (Lp.aestronglyMeasurable (G i j)) fun q hq ↦ ?_
    let q_inf : CircleLInfty := ContinuousMap.toLp ∞ (AddCircle.haarAddCircle (T := 1)) ℂ q
    let q₂ : CircleL2 := ContinuousMap.toLp 2 (AddCircle.haarAddCircle (T := 1)) ℂ q
    let prodL2 : CircleL2 := MeasureTheory.Lp.multiplicationOperator q_inf (G i j)
    have hprod_ae : (prodL2 : UnitAddCircle → ℂ) =ᵐ[AddCircle.haarAddCircle (T := 1)]
        ⇑(G i j) * ⇑q := by
      filter_upwards [MeasureTheory.Lp.multiplicationOperator_ae q_inf (G i j),
        ContinuousMap.coeFn_toLp (E := ℂ) (p := ∞) (𝕜 := ℂ)
          (AddCircle.haarAddCircle (T := 1)) q] with t h1 h2
      rw [h1, h2, Pi.mul_apply, smul_eq_mul, mul_comm]
    have hq2_ae : (q₂ : UnitAddCircle → ℂ) =ᵐ[AddCircle.haarAddCircle (T := 1)] ⇑q :=
      ContinuousMap.coeFn_toLp (E := ℂ) (p := 2) (𝕜 := ℂ) (AddCircle.haarAddCircle (T := 1)) q
    suffices hnorm : ‖prodL2‖ ≤ C * ‖q₂‖ by
      rw [← eLpNorm_congr_ae hprod_ae, ← Lp.eNorm_def, ← eLpNorm_congr_ae hq2_ae, ← Lp.eNorm_def,
        ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hC0]
      exact ENNReal.ofReal_le_ofReal hnorm
    have hsq : ‖prodL2‖ ^ 2 ≤ (C * ‖q₂‖) ^ 2 := by
      rw [← (tsum_fourierBasis_inner_sq prodL2).2]
      refine Real.tsum_le_of_sum_le (fun _ ↦ sq_nonneg _) fun s ↦ ?_
      obtain ⟨N₀, hN₀_mem⟩ := Filter.eventually_atTop.mp
        (TauCeti.eventually_fourierLp_smul_mem_hardySubmodule (g := q₂)
          (toLp_two_mem_span_fourierBasis hq))
      let M : ℕ := Int.toNat (max N₀ (∑ n ∈ s, Int.natAbs n : ℤ))
      have hM_mem : (fourierLp (T := 1) ∞ (M : ℤ) • q₂ : CircleL2) ∈ TauCeti.hardySubmodule :=
        hN₀_mem (M : ℤ) (le_trans (le_max_left _ _) (Int.self_le_toNat _))
      let qM_hardy : TauCeti.HardySpace := ⟨_, hM_mem⟩
      let h_vec : FinHardySpace k := lp.single 2 j qM_hardy
      have hh_mem : h_vec ∈ finHInftySubmodule k := by
        rw [mem_finHInftySubmodule_iff]
        intro r
        by_cases hrj : r = j
        · subst hrj
          have ha_mem :
              fourierLp (T := 1) ∞ (M : ℤ) * q_inf ∈ TauCeti.hardyMultiplierAlgebra := by
            rw [TauCeti.mem_hardyMultiplierAlgebra_iff]
            intro n hn
            have hae :
                ⇑(fourierLp (T := 1) ∞ (M : ℤ) * q_inf) =ᵐ[AddCircle.haarAddCircle (T := 1)]
                  ⇑(qM_hardy : CircleL2) := by
              filter_upwards [Lp.coeFn_mul (fourierLp (T := 1) ∞ (M : ℤ)) q_inf,
                coeFn_fourierLp (T := 1) ∞ (M : ℤ),
                ContinuousMap.coeFn_toLp (E := ℂ) (p := ∞) (𝕜 := ℂ)
                  (AddCircle.haarAddCircle (T := 1)) q,
                coeFn_fourierLp_smul (T := 1) (M : ℤ) q₂, hq2_ae] with t hm hfm hqi hsm hq2
              rw [hm, Pi.mul_apply, hfm, hqi, hsm, hq2]
            rw [fourierCoeff_congr_ae hae]
            exact TauCeti.HardySpace.fourierCoeff_eq_zero qM_hardy hn
          refine ⟨⟨fourierLp (T := 1) ∞ (M : ℤ) * q_inf, ha_mem⟩, ?_⟩
          rw [lp.single_apply_self]
          apply Subtype.ext
          rw [TauCeti.coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra ha_mem]
          apply Lp.ext
          filter_upwards [MeasureTheory.Lp.multiplicationOperator_ae
              (fourierLp (T := 1) ∞ (M : ℤ) * q_inf) (TauCeti.hardyBasis 0 : CircleL2),
            Lp.coeFn_mul (fourierLp (T := 1) ∞ (M : ℤ)) q_inf,
            coeFn_fourierLp (T := 1) ∞ (M : ℤ),
            ContinuousMap.coeFn_toLp (E := ℂ) (p := ∞) (𝕜 := ℂ)
              (AddCircle.haarAddCircle (T := 1)) q,
            coeFn_fourierLp (T := 1) 2 0,
            coeFn_fourierLp_smul (T := 1) (M : ℤ) q₂, hq2_ae] with
            t hmul hmp hfm hqi h0 hsm hq2
          rw [hmul, smul_eq_mul, hmp, Pi.mul_apply, hfm, hqi, TauCeti.coe_hardyBasis,
            Nat.cast_zero, coe_fourierBasis, h0, fourier_zero, mul_one, hsm, hq2]
        · exact ⟨0, by rw [lp.single_apply_ne 2 j _ hrj]; simp⟩
      have hn_nonneg : ∀ n ∈ s, 0 ≤ n + (M : ℤ) := fun n hn ↦ by
        have h1 : -n ≤ (∑ x ∈ s, Int.natAbs x : ℤ) := by
          have hle : (Int.natAbs n : ℤ) ≤ ∑ x ∈ s, (Int.natAbs x : ℤ) := by
            exact_mod_cast Finset.single_le_sum (fun x _ ↦ Nat.zero_le (Int.natAbs x)) hn
          omega
        have h2 : (∑ x ∈ s, Int.natAbs x : ℤ) ≤ (M : ℤ) :=
          le_trans (le_max_right _ _) (Int.self_le_toNat _)
        omega
      let idx (n : ℤ) : ℕ := Int.toNat (n + (M : ℤ))
      have hidx_coe (n : ℤ) (hn : n ∈ s) : (idx n : ℤ) = n + (M : ℤ) :=
        Int.toNat_of_nonneg (hn_nonneg n hn)
      have hidx_inj : Set.InjOn idx s := fun n₁ hn₁ n₂ hn₂ h ↦ by
        have h' : (idx n₁ : ℤ) = (idx n₂ : ℤ) := congrArg Nat.cast h
        rw [hidx_coe n₁ hn₁, hidx_coe n₂ hn₂] at h'
        omega
      let hdom : toeplitzDomain G := ⟨h_vec, finHInftySubmodule_le_toeplitzDomain G hh_mem⟩
      let th := l2MatrixToeplitz G hdom
      have hinner_eq : ∀ n ∈ s,
          ⟪fourierBasis (T := 1) n, prodL2⟫_ℂ = ⟪TauCeti.hardyBasis (idx n), th i⟫_ℂ := by
        intro n hn
        dsimp only [th]
        rw [l2MatrixToeplitz_apply]
        change ⟪fourierBasis (T := 1) n, prodL2⟫_ℂ =
          ⟪TauCeti.hardyBasis (idx n),
            TauCeti.hardySubmodule.orthogonalProjectionOnto (toeplitzRowL2 G hdom i)⟫_ℂ
        rw [← inner_conj_symm (TauCeti.hardyBasis (idx n)),
          inner_orthogonalProjectionOnto_hardy_right,
          inner_conj_symm, TauCeti.coe_hardyBasis, hidx_coe n hn,
          L2.inner_def (𝕜 := ℂ), L2.inner_def (𝕜 := ℂ)]
        refine integral_congr_ae ?_
        have hdom_ae :
            (toeplitzRowL2 G hdom i : UnitAddCircle → ℂ) =ᵐ[AddCircle.haarAddCircle (T := 1)]
              fun t ↦ (G i j : UnitAddCircle → ℂ) t *
                ((qM_hardy : CircleL2) : UnitAddCircle → ℂ) t := by
          filter_upwards [toeplitzRowL2_ae G hdom i] with t ht
          rw [ht, Finset.sum_eq_single j (fun r _ hrj ↦ by
              change
                (G i r : UnitAddCircle → ℂ) t * ((h_vec r : CircleL2) : UnitAddCircle → ℂ) t = 0
              have hr0 : (h_vec r : CircleL2) = 0 := by
                change ((lp.single (E := fun _ : Fin k ↦ TauCeti.HardySpace)
                  2 j qM_hardy r : TauCeti.HardySpace) : CircleL2) = 0
                rw [lp.single_apply_ne (E := fun _ : Fin k ↦ TauCeti.HardySpace) 2 j _ hrj]; rfl
              rw [hr0]; simp)
            (fun hj ↦ absurd (Finset.mem_univ j) hj)]
          change (G i j : UnitAddCircle → ℂ) t *
            ((lp.single (E := fun _ : Fin k ↦ TauCeti.HardySpace)
              2 j qM_hardy j : TauCeti.HardySpace) : CircleL2) t = _
          rw [lp.single_apply_self (E := fun _ : Fin k ↦ TauCeti.HardySpace)]
        filter_upwards [coeFn_fourierLp (T := 1) 2 n, hprod_ae,
          coeFn_fourierLp (T := 1) 2 (n + (M : ℤ)), hdom_ae,
          coeFn_fourierLp_smul (T := 1) (M : ℤ) q₂, hq2_ae] with
          t hn2 hpr hnm hdom_t hqm hq2
        rw [coe_fourierBasis, hn2, hnm, hpr, Pi.mul_apply, hdom_t, hqm,
          hq2, RCLike.inner_apply, RCLike.inner_apply, ← RCLike.star_def]
        have hunit :
            star ((fourier (T := 1) (M : ℤ)) t) * ((fourier (T := 1) (M : ℤ)) t) = 1 := by
          rw [RCLike.star_def, ← fourier_neg, ← fourier_add, neg_add_cancel, fourier_zero]
        have hfourier : star ((fourier (T := 1) (n + (M : ℤ))) t) *
            ((fourier (T := 1) (M : ℤ)) t) = star ((fourier (T := 1) n) t) := by
          have hadd : (fourier (T := 1) (n + (M : ℤ))) t =
              (fourier (T := 1) n) t * (fourier (T := 1) (M : ℤ)) t := fourier_add
          rw [hadd, star_mul', mul_assoc, hunit, mul_one]
        calc ((G i j : UnitAddCircle → ℂ) t * q t) * star ((fourier (T := 1) n) t)
            = ((G i j : UnitAddCircle → ℂ) t * q t) *
                (star ((fourier (T := 1) (n + (M : ℤ))) t) * ((fourier (T := 1) (M : ℤ)) t)) := by
              rw [hfourier]
          _ = ((G i j : UnitAddCircle → ℂ) t * ((fourier (T := 1) (M : ℤ)) t * q t)) *
                star ((fourier (T := 1) (n + (M : ℤ))) t) := by ring
      have hsum_le : (∑ n ∈ s, ‖⟪fourierBasis (T := 1) n, prodL2⟫_ℂ‖ ^ 2) ≤ ‖th i‖ ^ 2 := by
        calc (∑ n ∈ s, ‖⟪fourierBasis (T := 1) n, prodL2⟫_ℂ‖ ^ 2)
            = ∑ n ∈ s, ‖⟪TauCeti.hardyBasis (idx n), th i⟫_ℂ‖ ^ 2 :=
              Finset.sum_congr rfl fun n hn ↦ by rw [hinner_eq n hn]
          _ = ∑ k ∈ s.image idx, ‖⟪TauCeti.hardyBasis k, th i⟫_ℂ‖ ^ 2 :=
              (Finset.sum_image (f := fun k : ℕ ↦ ‖⟪TauCeti.hardyBasis k, th i⟫_ℂ‖ ^ 2)
                hidx_inj).symm
          _ ≤ ∑' k : ℕ, ‖⟪TauCeti.hardyBasis k, th i⟫_ℂ‖ ^ 2 :=
              Summable.sum_le_tsum (s.image idx) (fun _ _ ↦ sq_nonneg _)
                ((TauCeti.hardyBasis.orthonormal.inner_products_summable (th i)))
          _ = ‖th i‖ ^ 2 := by
              have hb := (isHilbertFrame_iff.mp (isParsevalFrame_iff.mp
                TauCeti.hardyBasis.isParsevalFrame)).2.2 (th i)
              exact le_antisymm (by simpa using hb.2.2) (by simpa using hb.2.1)
      have hh_norm : ‖h_vec‖ = ‖q₂‖ := by
        rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]
        change ‖(fourierLp (T := 1) ∞ (M : ℤ) • q₂ : CircleL2)‖ = ‖q₂‖
        rw [← MeasureTheory.Lp.multiplicationOperator_apply]
        exact MeasureTheory.Lp.norm_multiplicationOperator_apply_of_ae_norm_eq_one
          (ae_norm_fourierLp_eq_one (T := 1) ∞ (M : ℤ)) q₂
      have hprod_le : ‖th i‖ ≤ C * ‖q₂‖ :=
        (lp.norm_apply_le_norm two_ne_zero th i).trans
          ((hC h_vec hh_mem).trans_eq (by rw [hh_norm]))
      exact hsum_le.trans
        ((sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC0 (norm_nonneg _))).mpr hprod_le)
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC0 (norm_nonneg _))).mp hsq
  exact memLp_iff.mpr (htop.trans_lt ENNReal.ofReal_lt_top)

/-- For $G \in (L^2)^{m \times k}$, $T_G$ is bounded on $D_G$ if and only if $G_{i,j} \in
L^\infty(\mathbb{T})$ for all $i, j$. -/
theorem l2MatrixToeplitz_bounded_iff_mem_lInfty {m k : ℕ} (G : L2Matrix m k) :
    (∃ C ≥ (0 : ℝ), ∀ h : toeplitzDomain G,
      ‖l2MatrixToeplitz G h‖ ≤ C * ‖(h : FinHardySpace k)‖) ↔
      ∀ (i : Fin m) (j : Fin k), MemLp (⇑(G i j)) ∞ (AddCircle.haarAddCircle (T := 1)) := by
  constructor
  · rintro ⟨C, hC0, hC⟩ i j
    exact memLp_top_of_bound_on_finHInfty G hC0
      (fun h hh ↦ hC ⟨h, finHInftySubmodule_le_toeplitzDomain G hh⟩) i j
  · intro hmem
    let G_inf : LInftyMatrix m k := Matrix.of fun i j ↦ (hmem i j).toLp (G i j)
    have hG : ∀ (i : Fin m) (j : Fin k),
        (G_inf i j : UnitAddCircle → ℂ) =ᵐ[AddCircle.haarAddCircle (T := 1)]
          (G i j : UnitAddCircle → ℂ) := fun i j ↦ (hmem i j).coeFn_toLp
    refine ⟨‖lInftyMatrixToeplitz G_inf‖, norm_nonneg (lInftyMatrixToeplitz G_inf), fun h ↦ ?_⟩
    rw [l2MatrixToeplitz_eq_lInftyMatrixToeplitz G_inf G hG h]
    exact (lInftyMatrixToeplitz G_inf).le_opNorm h.1

/-- For $G \in (L^2)^{m \times k}$, $T_G$ is bounded on $(H^\infty)^k$ if and only if
$G_{i,j} \in L^\infty(\mathbb{T})$ for all $i, j$. -/
theorem l2MatrixToeplitz_bounded_on_finHInfty_iff_mem_lInfty {m k : ℕ} (G : L2Matrix m k) :
    (∃ C ≥ (0 : ℝ), ∀ (h : FinHardySpace k) (hh : h ∈ finHInftySubmodule k),
      ‖l2MatrixToeplitz G ⟨h, finHInftySubmodule_le_toeplitzDomain G hh⟩‖ ≤ C * ‖h‖) ↔
      ∀ (i : Fin m) (j : Fin k), MemLp (⇑(G i j)) ∞ (AddCircle.haarAddCircle (T := 1)) := by
  refine ⟨fun ⟨C, hC0, hC⟩ ↦ memLp_top_of_bound_on_finHInfty G hC0 hC, fun hmem ↦ ?_⟩
  obtain ⟨C, hC0, hC⟩ := (l2MatrixToeplitz_bounded_iff_mem_lInfty G).mpr hmem
  exact ⟨C, hC0, fun h hh ↦ hC ⟨h, finHInftySubmodule_le_toeplitzDomain G hh⟩⟩

/-- On $(H^\infty)^m$, the densely defined adjoint symbol Toeplitz operator
`vecSymbolToeplitzStar` agrees identically with the $0$-th coordinate of `l2MatrixToeplitz`
for the conjugate-transpose $1 \times m$ symbol $G^*$. -/
theorem vecSymbolToeplitzStar_eq_l2MatrixToeplitz {m : ℕ} (g : FinHardySpace m)
    {h : FinHardySpace m} (hh : h ∈ finHInftySubmodule m) :
    let G : L2Matrix m 1 := Matrix.of fun i _ ↦ (g i : CircleL2)
    vecSymbolToeplitzStar g h =
      l2MatrixToeplitz (l2MatrixConjTranspose G)
        ⟨h, finHInftySubmodule_le_toeplitzDomain _ hh⟩ 0 := by
  intro G
  apply TauCeti.hardyBasis.repr.injective
  ext n
  rw [hardyBasis_repr_vecSymbolToeplitzStar g hh n, HilbertBasis.repr_apply_apply,
    l2MatrixToeplitz_apply]
  change ⟪(finHardyShift m ^ n) g, h⟫_ℂ =
    ⟪TauCeti.hardyBasis n,
      TauCeti.hardySubmodule.orthogonalProjectionOnto
        (toeplitzRowL2 (l2MatrixConjTranspose G)
          ⟨h, finHInftySubmodule_le_toeplitzDomain _ hh⟩ 0)⟫_ℂ
  rw [← inner_conj_symm (TauCeti.hardyBasis n), inner_orthogonalProjectionOnto_hardy_right,
    inner_conj_symm, TauCeti.coe_hardyBasis, lp.inner_eq_tsum, tsum_fintype]
  have hinner : (∑ i : Fin m, ⟪(finHardyShift m ^ n) g i, h i⟫_ℂ) =
      ∑ i : Fin m, ⟪((finHardyShift m ^ n) g i : CircleL2), (h i : CircleL2)⟫_ℂ :=
    Finset.sum_congr rfl fun i _ ↦ Submodule.coe_inner _ _ _
  rw [hinner, sum_circleL2_inner_eq_integral, circleL2_inner_eq_integral]
  refine integral_congr_ae ?_
  have hshift_eq : ∀ i : Fin m,
      (((finHardyShift m ^ n) g i : TauCeti.HardySpace) : CircleL2) =
        MeasureTheory.Lp.multiplicationOperator (fourierLp (T := 1) ∞ (n : ℤ))
          (g i : CircleL2) := fun i ↦ by
    rw [finHardyShift_pow_apply, TauCeti.hardyShift_pow,
      TauCeti.coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra
        (TauCeti.isInnerMultiplier_fourierLp_natCast n).mem_hardyMultiplierAlgebra]
  have hmul_ae : ∀ i : Fin m,
      (((finHardyShift m ^ n) g i : CircleL2) : UnitAddCircle → ℂ)
        =ᵐ[AddCircle.haarAddCircle (T := 1)]
      fun t ↦ (fourier (T := 1) (n : ℤ) t) * ((g i : CircleL2) : UnitAddCircle → ℂ) t :=
    fun i ↦ by
      rw [hshift_eq i]
      filter_upwards [MeasureTheory.Lp.multiplicationOperator_ae (fourierLp (T := 1) ∞ (n : ℤ))
          (g i : CircleL2),
        coeFn_fourierLp (T := 1) ∞ (n : ℤ)] with t h1 h2
      rw [h1, h2, smul_eq_mul]
  filter_upwards [eventually_all.mpr hmul_ae, coeFn_fourierLp (T := 1) 2 (n : ℤ),
    toeplitzRowL2_ae (l2MatrixConjTranspose G)
      ⟨h, finHInftySubmodule_le_toeplitzDomain _ hh⟩ 0,
    eventually_all.mpr fun i : Fin m ↦ Lp.coeFn_star (g i : CircleL2)] with
    t hgi hfn hrow hst
  rw [coe_fourierBasis, hfn, hrow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hgi i, star_mul', l2MatrixConjTranspose_apply]
  dsimp only [G, Matrix.of_apply]
  rw [hst i, Pi.star_apply]
  ring

/-! ### Section 2: Densely Defined Matrix Multiplication Operators $M_G$ -/

/-- The densely defined matrix multiplication operator $M_G : (L^\infty)^k \subset (L^2)^k \to
(L^2)^m$ associated with $G \in (L^2)^{m \times k}$. -/
noncomputable def l2MatrixMulOp {m k : ℕ} (G : L2Matrix m k)
    (h : Fin k → CircleLInfty) : FinL2Space m :=
  ∑ i : Fin m, lp.singleContinuousLinearMap ℂ (fun _ : Fin m ↦ CircleL2) 2 i
    (∑ j : Fin k, MeasureTheory.Lp.multiplicationOperator (h j) (G i j))

theorem l2MatrixMulOp_def {m k : ℕ} (G : L2Matrix m k) (h : Fin k → CircleLInfty) :
    l2MatrixMulOp G h =
      ∑ i : Fin m, lp.singleContinuousLinearMap ℂ (fun _ : Fin m ↦ CircleL2) 2 i
        (∑ j : Fin k, MeasureTheory.Lp.multiplicationOperator (h j) (G i j)) := by rfl

@[simp]
theorem l2MatrixMulOp_apply {m k : ℕ} (G : L2Matrix m k)
    (h : Fin k → CircleLInfty) (i : Fin m) :
    l2MatrixMulOp G h i =
      ∑ j : Fin k, MeasureTheory.Lp.multiplicationOperator (h j) (G i j) :=
  sum_singleCLM_apply
    (fun r ↦ ∑ j : Fin k, MeasureTheory.Lp.multiplicationOperator (h j) (G r j)) i

/-- Almost-everywhere coordinate evaluation of $M_G \vec{h}$. -/
theorem ae_l2MatrixMulOp_apply {m k : ℕ} (G : L2Matrix m k)
    (h : Fin k → CircleLInfty) (i : Fin m) :
    (l2MatrixMulOp G h i : UnitAddCircle → ℂ) =ᵐ[AddCircle.haarAddCircle (T := 1)]
      fun t ↦ ∑ j : Fin k, (G i j : UnitAddCircle → ℂ) t * (h j : UnitAddCircle → ℂ) t := by
  rw [l2MatrixMulOp_apply]
  have hmul : ∀ j : Fin k,
      (MeasureTheory.Lp.multiplicationOperator (h j) (G i j) : UnitAddCircle → ℂ)
        =ᵐ[AddCircle.haarAddCircle (T := 1)]
        fun t ↦ (G i j : UnitAddCircle → ℂ) t * (h j : UnitAddCircle → ℂ) t := fun j ↦ by
    filter_upwards [MeasureTheory.Lp.multiplicationOperator_ae (h j) (G i j)] with t ht
    rw [ht, smul_eq_mul, mul_comm]
  filter_upwards [coeFn_sum_circleL2 Finset.univ
      (fun j : Fin k ↦ MeasureTheory.Lp.multiplicationOperator (h j) (G i j)),
    eventually_all.mpr hmul] with t hsum hj
  rw [hsum]
  exact Finset.sum_congr rfl fun j _ ↦ hj j

/-- Additivity of $M_G \vec{h}$ in $\vec{h} \in (L^\infty)^k$. -/
theorem l2MatrixMulOp_add {m k : ℕ} (G : L2Matrix m k) (h₁ h₂ : Fin k → CircleLInfty) :
    l2MatrixMulOp G (h₁ + h₂) = l2MatrixMulOp G h₁ + l2MatrixMulOp G h₂ := by
  refine lp.ext (funext fun i ↦ ?_)
  rw [lp.coeFn_add, Pi.add_apply, l2MatrixMulOp_apply, l2MatrixMulOp_apply,
    l2MatrixMulOp_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Pi.add_apply, MeasureTheory.Lp.multiplicationOperator_add, add_apply]

/-- Complex scalar linearity of $M_G \vec{h}$ in $\vec{h} \in (L^\infty)^k$. -/
theorem l2MatrixMulOp_smul {m k : ℕ} (G : L2Matrix m k) (c : ℂ) (h : Fin k → CircleLInfty) :
    l2MatrixMulOp G (c • h) = c • l2MatrixMulOp G h := by
  refine lp.ext (funext fun i ↦ ?_)
  rw [lp.coeFn_smul, Pi.smul_apply, l2MatrixMulOp_apply, l2MatrixMulOp_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Pi.smul_apply, MeasureTheory.Lp.multiplicationOperator_smul, smul_apply]

/-- Formal adjoint relation $\langle M_G \vec{h}, \vec{f} \rangle_{(L^2)^m} =
\langle \vec{h}, M_{G^*} \vec{f} \rangle_{(L^2)^k}$ for $\vec{h} \in (L^\infty)^k$ and
$\vec{f} \in (L^\infty)^m$. -/
theorem inner_l2MatrixMulOp {m k : ℕ} (G : L2Matrix m k)
    (h : Fin k → CircleLInfty) (f : Fin m → CircleLInfty) :
    ⟪l2MatrixMulOp G h, finLInftyToL2 f⟫_ℂ =
      ⟪finLInftyToL2 h, l2MatrixMulOp (l2MatrixConjTranspose G) f⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum, tsum_fintype, tsum_fintype]
  have hlhs : (∑ i : Fin m, ⟪l2MatrixMulOp G h i, finLInftyToL2 f i⟫_ℂ) =
      ∫ t : UnitAddCircle, ∑ i : Fin m, ∑ j : Fin k,
        star ((G i j : UnitAddCircle → ℂ) t) *
          star ((h j : UnitAddCircle → ℂ) t) *
            (f i : UnitAddCircle → ℂ) t
        ∂AddCircle.haarAddCircle (T := 1) := by
    have hterm : (∑ i : Fin m, ⟪l2MatrixMulOp G h i, finLInftyToL2 f i⟫_ℂ) =
        ∑ i : Fin m, ⟪l2MatrixMulOp G h i, scalarLInftyToL2 (f i)⟫_ℂ :=
      Finset.sum_congr rfl fun i _ ↦ by rw [finLInftyToL2_apply]
    rw [hterm, sum_circleL2_inner_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [eventually_all.mpr (ae_l2MatrixMulOp_apply G h),
      eventually_all.mpr fun i : Fin m ↦ scalarLInftyToL2_ae (f i)] with t hmul hf
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hmul i, hf i, star_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [star_mul']
  have hrhs : (∑ j : Fin k, ⟪finLInftyToL2 h j,
        l2MatrixMulOp (l2MatrixConjTranspose G) f j⟫_ℂ) =
      ∫ t : UnitAddCircle, ∑ j : Fin k, ∑ i : Fin m,
        star ((G i j : UnitAddCircle → ℂ) t) *
          star ((h j : UnitAddCircle → ℂ) t) *
            (f i : UnitAddCircle → ℂ) t
        ∂AddCircle.haarAddCircle (T := 1) := by
    have hterm : (∑ j : Fin k, ⟪finLInftyToL2 h j,
          l2MatrixMulOp (l2MatrixConjTranspose G) f j⟫_ℂ) =
        ∑ j : Fin k, ⟪scalarLInftyToL2 (h j), l2MatrixMulOp (l2MatrixConjTranspose G) f j⟫_ℂ :=
      Finset.sum_congr rfl fun j _ ↦ by rw [finLInftyToL2_apply]
    rw [hterm, sum_circleL2_inner_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [eventually_all.mpr fun j : Fin k ↦ scalarLInftyToL2_ae (h j),
      eventually_all.mpr (ae_l2MatrixMulOp_apply (l2MatrixConjTranspose G) f),
      eventually_all.mpr fun j : Fin k ↦
        eventually_all.mpr fun i : Fin m ↦ Lp.coeFn_star (G i j)] with t hh hmul hst
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hh j, hmul j, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [l2MatrixConjTranspose_apply, hst j i, Pi.star_apply]
    ring
  rw [hlhs, hrhs]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ Finset.sum_comm)

/-- When $G \in (L^\infty)^{m \times k}$ represents an $L^2$ matrix symbol, $M_G$ agrees with
`matrixMulOp`. -/
theorem l2MatrixMulOp_eq_matrixMulOp {m k : ℕ}
    (G_inf : LInftyMatrix m k) (G : L2Matrix m k)
    (hG : ∀ (i : Fin m) (j : Fin k),
      (G_inf i j : UnitAddCircle → ℂ) =ᵐ[AddCircle.haarAddCircle (T := 1)]
        (G i j : UnitAddCircle → ℂ))
    (h : Fin k → CircleLInfty) :
    l2MatrixMulOp G h = matrixMulOp G_inf (finLInftyToL2 h) := by
  refine lp.ext (funext fun i ↦ ?_)
  rw [l2MatrixMulOp_apply, matrixMulOp_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [finLInftyToL2_apply]
  apply Lp.ext
  filter_upwards [MeasureTheory.Lp.multiplicationOperator_ae (h j) (G i j),
    MeasureTheory.Lp.multiplicationOperator_ae (G_inf i j) (scalarLInftyToL2 (h j)),
    scalarLInftyToL2_ae (h j), hG i j] with t h1 h2 hsc hg
  rw [h1, h2, hsc, hg, smul_eq_mul, smul_eq_mul, mul_comm]

/-- For $G \in (L^2)^{m \times k}$, $M_G$ is bounded on $(L^\infty)^k$ (with respect to the
$(L^2)^k$ norm) if and only if $G_{i,j} \in L^\infty(\mathbb{T})$ for all $i, j$. -/
theorem l2MatrixMulOp_bounded_iff_mem_lInfty {m k : ℕ} (G : L2Matrix m k) :
    (∃ C ≥ (0 : ℝ), ∀ h : Fin k → CircleLInfty,
      ‖l2MatrixMulOp G h‖ ≤ C * ‖finLInftyToL2 h‖) ↔
      ∀ (i : Fin m) (j : Fin k), MemLp (⇑(G i j)) ∞ (AddCircle.haarAddCircle (T := 1)) := by
  constructor
  · rintro ⟨C, hC0, hC⟩ i j
    have htop : eLpNorm (⇑(G i j)) ∞ (AddCircle.haarAddCircle (T := 1)) ≤ ENNReal.ofReal C := by
      refine TauCeti.eLpNorm_top_le_of_forall_mem_span_fourier (p := 2) ENNReal.ofNat_ne_top
        (Lp.aestronglyMeasurable (G i j)) fun q _ ↦ ?_
      let q_inf : CircleLInfty := ContinuousMap.toLp ∞ (AddCircle.haarAddCircle (T := 1)) ℂ q
      let q₂ : CircleL2 := ContinuousMap.toLp 2 (AddCircle.haarAddCircle (T := 1)) ℂ q
      let u : Fin k → CircleLInfty := Pi.single j q_inf
      have hu_mul :
          l2MatrixMulOp G u i = MeasureTheory.Lp.multiplicationOperator q_inf (G i j) := by
        rw [l2MatrixMulOp_apply]
        rw [Finset.sum_eq_single j (fun r _ hrj ↦ by simp [u, Pi.single_eq_of_ne hrj])
          (fun hj ↦ absurd (Finset.mem_univ j) hj)]
        simp [u]
      have hu_ae : (l2MatrixMulOp G u i : UnitAddCircle → ℂ)
          =ᵐ[AddCircle.haarAddCircle (T := 1)] ⇑(G i j) * ⇑q := by
        rw [hu_mul]
        filter_upwards [MeasureTheory.Lp.multiplicationOperator_ae q_inf (G i j),
          ContinuousMap.coeFn_toLp (E := ℂ) (p := ∞) (𝕜 := ℂ)
            (AddCircle.haarAddCircle (T := 1)) q] with t h1 h2
        rw [h1, h2, Pi.mul_apply, smul_eq_mul, mul_comm]
      have hu_l2 : finLInftyToL2 u = lp.single 2 j q₂ := by
        refine lp.ext (funext fun r ↦ ?_); rw [finLInftyToL2_apply]; dsimp only [u]
        by_cases hrj : r = j
        · subst hrj; rw [Pi.single_eq_same, lp.single_apply_self]; apply Lp.ext
          exact (scalarLInftyToL2_ae q_inf).trans
            ((ContinuousMap.coeFn_toLp (E := ℂ) (p := ∞) (𝕜 := ℂ)
              (AddCircle.haarAddCircle (T := 1)) q).trans
            (ContinuousMap.coeFn_toLp (E := ℂ) (p := 2) (𝕜 := ℂ)
              (AddCircle.haarAddCircle (T := 1)) q).symm)
        · rw [Pi.single_eq_of_ne hrj, scalarLInftyToL2_zero, lp.single_apply_ne 2 j _ hrj]
      have hle : ‖l2MatrixMulOp G u i‖ ≤ C * ‖q₂‖ := by
        have h1 := (lp.norm_apply_le_norm two_ne_zero (l2MatrixMulOp G u) i).trans (hC u)
        rwa [hu_l2, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)] at h1
      rw [← eLpNorm_congr_ae hu_ae, ← Lp.eNorm_def,
        ← eLpNorm_congr_ae (ContinuousMap.coeFn_toLp (E := ℂ) (p := 2) (𝕜 := ℂ)
          (AddCircle.haarAddCircle (T := 1)) q), ← Lp.eNorm_def,
        ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hC0]
      exact ENNReal.ofReal_le_ofReal hle
    exact memLp_iff.mpr (htop.trans_lt ENNReal.ofReal_lt_top)
  · intro hmem
    let G_inf : LInftyMatrix m k := Matrix.of fun i j ↦ (hmem i j).toLp (G i j)
    have hG : ∀ (i : Fin m) (j : Fin k),
        (G_inf i j : UnitAddCircle → ℂ) =ᵐ[AddCircle.haarAddCircle (T := 1)]
          (G i j : UnitAddCircle → ℂ) := fun i j ↦ (hmem i j).coeFn_toLp
    refine ⟨‖matrixMulOp G_inf‖, norm_nonneg _, fun h ↦ ?_⟩
    rw [l2MatrixMulOp_eq_matrixMulOp G_inf G hG h]
    exact (matrixMulOp G_inf).le_opNorm (finLInftyToL2 h)

/-- On $(L^\infty)^m$, the densely defined adjoint multiplication operator `vecSymbolMulOpStar`
agrees identically with the $0$-th coordinate of `l2MatrixMulOp` for the conjugate-transpose
$1 \times m$ symbol $G^*$. -/
theorem vecSymbolMulOpStar_eq_l2MatrixMulOp {m : ℕ} (g : FinL2Space m)
    (h : Fin m → CircleLInfty) :
    let G : L2Matrix m 1 := Matrix.of fun i _ ↦ g i
    vecSymbolMulOpStar g h = l2MatrixMulOp (l2MatrixConjTranspose G) h 0 := by
  intro G
  apply (fourierBasis (T := 1)).repr.injective
  ext n
  rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply,
    ← inner_clmZPow_finBilateralShift_finLInftyToL2 g h n,
    lp.inner_eq_tsum, tsum_fintype, sum_circleL2_inner_eq_integral, circleL2_inner_eq_integral]
  refine integral_congr_ae ?_
  have hshift : ∀ i : Fin m,
      ((clmZPow (finBilateralShift m) n g i : CircleL2) : UnitAddCircle → ℂ)
        =ᵐ[AddCircle.haarAddCircle (T := 1)]
      fun t ↦ (fourier (T := 1) n t) * (g i : UnitAddCircle → ℂ) t := fun i ↦ by
    rw [clmZPow_vecBilateralShift_apply, clmZPow_scalarBilateralShift]
    filter_upwards [MeasureTheory.Lp.multiplicationOperator_ae (fourierLp (T := 1) ∞ n) (g i),
      coeFn_fourierLp (T := 1) ∞ n] with t h1 h2
    rw [h1, h2, smul_eq_mul]
  filter_upwards [eventually_all.mpr hshift,
    eventually_all.mpr fun i : Fin m ↦ scalarLInftyToL2_ae (h i),
    coeFn_fourierLp (T := 1) 2 n,
    ae_l2MatrixMulOp_apply (l2MatrixConjTranspose G) h 0,
    eventually_all.mpr fun i : Fin m ↦ Lp.coeFn_star (g i)] with t hgi hhi hfn hmul hst
  rw [coe_fourierBasis, hfn, hmul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [finLInftyToL2_apply, hgi i, hhi i, l2MatrixConjTranspose_apply]
  dsimp only [G, Matrix.of_apply]
  rw [star_mul', hst i, Pi.star_apply]
  ring

/-! ### Section 3: Co-Analytic Mode Action and Minimality Equivalence -/

/-- Action of the co-analytic Toeplitz operator $T_{\bar{b}}$ on the constant mode $e_0$:
$T_{\bar{b}} e_0 = \overline{b(0)} e_0$ for any $b \in H^\infty(\mathbb{T})$. -/
theorem toeplitz_star_hardyBasis_zero (b : TauCeti.hardyMultiplierAlgebra) :
    TauCeti.toeplitz (star b.1) (TauCeti.hardyBasis 0) =
      star (evalHInftyDisk b 0) • TauCeti.hardyBasis 0 := by
  apply TauCeti.hardyBasis.repr.injective
  ext n
  rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, HilbertBasis.repr_self,
    lp.single_apply]
  cases n with
  | zero =>
    simp only [Pi.single_eq_same, mul_one]
    rw [HilbertBasis.repr_apply_apply, ← TauCeti.adjoint_toeplitz b.1,
      ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm,
      ← HilbertBasis.repr_apply_apply, TauCeti.hardyBasis_repr]
    simp [evalHInftyDisk_def]
  | succ k =>
    simp only [Pi.single_eq_of_ne (Nat.succ_ne_zero k), mul_zero]
    rw [HilbertBasis.repr_apply_apply, ← TauCeti.adjoint_toeplitz b.1,
      ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm,
      ← HilbertBasis.repr_apply_apply, TauCeti.hardyBasis_repr_toeplitz_apply,
      TauCeti.coe_hardyBasis, TauCeti.fourierCoeff_smul_fourierBasis]
    have hneg : (0 : ℤ) - ((k + 1 : ℕ) : ℤ) < 0 := by omega
    have hz := (TauCeti.mem_hardyMultiplierAlgebra_iff b.1).mp b.2 _ hneg
    simp only [Nat.cast_zero, Nat.cast_add, Nat.cast_one] at hz ⊢
    rw [hz, map_zero]

private lemma onesColTwo_entry (i : Fin 2) : onesColTwoHInftyMatrix i 0 = 1 := rfl
private lemma diagTwo_entry_00 (b₁ b₂ : TauCeti.hardyMultiplierAlgebra) :
    diagTwoHInftyMatrix b₁ b₂ 0 0 = b₁ := rfl
private lemma diagTwo_entry_01 (b₁ b₂ : TauCeti.hardyMultiplierAlgebra) :
    diagTwoHInftyMatrix b₁ b₂ 0 1 = 0 := rfl
private lemma diagTwo_entry_10 (b₁ b₂ : TauCeti.hardyMultiplierAlgebra) :
    diagTwoHInftyMatrix b₁ b₂ 1 0 = 0 := rfl
private lemma diagTwo_entry_11 (b₁ b₂ : TauCeti.hardyMultiplierAlgebra) :
    diagTwoHInftyMatrix b₁ b₂ 1 1 = b₂ := rfl

private lemma hInftyMatrixCol_onesColTwo_apply (i : Fin 2) :
    hInftyMatrixCol onesColTwoHInftyMatrix 0 i = TauCeti.hardyBasis 0 := by
  rw [hInftyMatrixCol_apply, onesColTwo_entry, Subalgebra.coe_one,
    ← map_one (algebraMap ℂ CircleLInfty), TauCeti.toeplitz_algebraMap, one_smul,
    ContinuousLinearMap.id_apply]

/-- Explicit $0$-th coordinate of the Example 2.10 generator
$\vec{g} = P_{K_\Theta} \begin{pmatrix} 1 \\ 1 \end{pmatrix}$ (`main.tex` line 669):
$g_0 = (1 - \overline{b_1(0)} b_1) e_0$. -/
theorem diagTwoGenerator_apply_zero {b₁ b₂ : TauCeti.hardyMultiplierAlgebra}
    (hb₁ : TauCeti.IsInnerMultiplier b₁.1) (hb₂ : TauCeti.IsInnerMultiplier b₂.1) :
    (diagTwoGenerator b₁ b₂ 0 : FinHardySpace 2) 0 =
      TauCeti.hardyBasis 0 -
        star (evalHInftyDisk b₁ 0) • TauCeti.toeplitz b₁.1 (TauCeti.hardyBasis 0) := by
  have hΘ := isRigidMatrix_diagTwoHInftyMatrix hb₁ hb₂
  change ((vecModelSpace (diagTwoHInftyMatrix b₁ b₂)).starProjection
    (hInftyMatrixCol onesColTwoHInftyMatrix 0)) 0 = _
  rw [hΘ.starProjection_vecModelSpace_apply, lp.coeFn_sub, Pi.sub_apply,
    hInftyMatrixCol_onesColTwo_apply, matrixToeplitz_apply, Fin.sum_univ_two,
    diagTwo_entry_00, diagTwo_entry_01, matrixToeplitzStar_apply, Fin.sum_univ_two,
    diagTwo_entry_00, diagTwo_entry_10, hInftyMatrixCol_onesColTwo_apply,
    toeplitz_star_hardyBasis_zero]
  simp only [Subalgebra.coe_zero, star_zero, map_zero, zero_apply, add_zero, map_smul]

/-- Explicit $1$-st coordinate of the Example 2.10 generator
$\vec{g} = P_{K_\Theta} \begin{pmatrix} 1 \\ 1 \end{pmatrix}$ (`main.tex` line 669):
$g_1 = (1 - \overline{b_2(0)} b_2) e_0$. -/
theorem diagTwoGenerator_apply_one {b₁ b₂ : TauCeti.hardyMultiplierAlgebra}
    (hb₁ : TauCeti.IsInnerMultiplier b₁.1) (hb₂ : TauCeti.IsInnerMultiplier b₂.1) :
    (diagTwoGenerator b₁ b₂ 0 : FinHardySpace 2) 1 =
      TauCeti.hardyBasis 0 -
        star (evalHInftyDisk b₂ 0) • TauCeti.toeplitz b₂.1 (TauCeti.hardyBasis 0) := by
  have hΘ := isRigidMatrix_diagTwoHInftyMatrix hb₁ hb₂
  change ((vecModelSpace (diagTwoHInftyMatrix b₁ b₂)).starProjection
    (hInftyMatrixCol onesColTwoHInftyMatrix 0)) 1 = _
  rw [hΘ.starProjection_vecModelSpace_apply, lp.coeFn_sub, Pi.sub_apply,
    hInftyMatrixCol_onesColTwo_apply, matrixToeplitz_apply, Fin.sum_univ_two,
    diagTwo_entry_10, diagTwo_entry_11]
  simp only [Subalgebra.coe_zero, map_zero, zero_apply, zero_add]
  rw [matrixToeplitzStar_apply, Fin.sum_univ_two, diagTwo_entry_01, diagTwo_entry_11,
    hInftyMatrixCol_onesColTwo_apply 1, toeplitz_star_hardyBasis_zero b₂]
  simp only [Subalgebra.coe_zero, star_zero, map_zero, zero_apply, zero_add, map_smul]

/-- **Example 2.9 (`exx1`, Avoiding repetitions, lines 631–632 of `arXiv:2203.01301v3`)** in full
generality ($u = 0$ or inner $u \in H^\infty$): $P_{K_u}(f_i e_0) = P_{K_u}(f_j e_0)$ if and only if
$f_i - f_j \in u H^\infty$. -/
theorem scalarModelSpace_starProjection_eq_iff_sub_mem_ideal_or_zero {k : ℕ}
    {u : TauCeti.hardyMultiplierAlgebra} (hu : u = 0 ∨ TauCeti.IsInnerMultiplier u.1)
    (f : Fin k → TauCeti.hardyMultiplierAlgebra) (i j : Fin k) :
    (vecModelSpace (scalarHInftyMatrix u)).starProjection (hInftyMatrixCol (rowHInftyMatrix f) i) =
      (vecModelSpace (scalarHInftyMatrix u)).starProjection
        (hInftyMatrixCol (rowHInftyMatrix f) j) ↔
      ∃ q : TauCeti.hardyMultiplierAlgebra, f i - f j = u * q := by
  rcases hu with rfl | hu
  · have hΘ : IsRigidMatrix (scalarHInftyMatrix 0) :=
      isRigidMatrix_scalarHInftyMatrix (Or.inl rfl)
    have hT0 : matrixToeplitz (scalarHInftyMatrix 0) = 0 := by
      ext1 h; ext1; ext1 r
      rw [matrixToeplitz_apply, Fin.sum_univ_one, scalarHInftyMatrix_apply, Subalgebra.coe_zero,
        map_zero, zero_apply]
      simp only [zero_apply, lp.coeFn_zero, Pi.zero_apply]
    have hproj (x : FinHardySpace 1) :
        (vecModelSpace (scalarHInftyMatrix 0)).starProjection x = x := by
      rw [hΘ.starProjection_vecModelSpace_apply, hT0, zero_apply, sub_zero]
    rw [hproj, hproj]
    constructor
    · intro hcol
      have h0 : TauCeti.toeplitz (f i).1 (TauCeti.hardyBasis 0) =
          TauCeti.toeplitz (f j).1 (TauCeti.hardyBasis 0) := by
        have h' := congrArg (fun x : FinHardySpace 1 ↦ x 0) hcol
        simpa only [hInftyMatrixCol_apply, rowHInftyMatrix_apply] using h'
      have hfij : f i = f j :=
        eq_of_forall_evalHInftyDisk_eq fun z _ ↦ by simp only [evalHInftyDisk_def, h0]
      exact ⟨0, by rw [hfij, sub_self, zero_mul]⟩
    · rintro ⟨q, hq⟩
      rw [zero_mul, sub_eq_zero] at hq
      ext1; ext1 r
      simp only [hInftyMatrixCol_apply, rowHInftyMatrix_apply, hq]
  · exact scalarModelSpace_starProjection_eq_iff_sub_mem_ideal hu f i j

/-- Extracting the $j_0$-th orbit from $\{S_u^n g_j : 0 \le j \le k\}$ breaks the frame property
if and only if removing $f_{j_0}$ from $\{f_j : 0 \le j \le k\}$ breaks the uniform Corona lower
bound with $|u(z)|^2$ on $\mathbb{D}$. -/
theorem scalarModelSpace_orbit_not_isHilbertFrame_extract_iff {k : ℕ}
    {u : TauCeti.hardyMultiplierAlgebra} (hu : u = 0 ∨ TauCeti.IsInnerMultiplier u.1)
    (f : Fin (k + 1) → TauCeti.hardyMultiplierAlgebra)
    (g : Fin (k + 1) → vecModelSpace (scalarHInftyMatrix u))
    (hg : ∀ j : Fin (k + 1), (g j : FinHardySpace 1) =
        (vecModelSpace (scalarHInftyMatrix u)).starProjection
          (hInftyMatrixCol (rowHInftyMatrix f) j))
    (j₀ : Fin (k + 1)) :
    (¬ ∃ A B : ℝ, IsHilbertFrame ℂ
        (unilateralOrbit (vecCompressedShift (scalarHInftyMatrix u)) (g ∘ j₀.succAbove)) A B) ↔
      ¬ ∃ η : ℝ, 0 < η ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1,
        η ^ 2 ≤ (∑ s : Fin k, ‖evalHInftyDisk (f (j₀.succAbove s)) z‖ ^ 2) +
          ‖evalHInftyDisk u z‖ ^ 2 := by
  refine not_congr
    (scalarModelSpace_orbit_isHilbertFrame_iff hu (f ∘ j₀.succAbove) (g ∘ j₀.succAbove)
      fun s ↦ ?_)
  rw [Function.comp_apply, hg (j₀.succAbove s)]
  congr 1
  refine lp.ext (funext fun r ↦ ?_)
  rw [hInftyMatrixCol_apply, hInftyMatrixCol_apply, rowHInftyMatrix_apply, rowHInftyMatrix_apply,
    Function.comp_apply]

/-- Full minimality equivalence in scalar model spaces: $\{S_u^n g_j : 0 \le j \le k\}$ is a
minimal frame of orbits for $K_u$ if and only if $\{f_j : 0 \le j \le k\}$ is a minimal family
satisfying the uniform Corona lower bound with $|u(z)|^2$ on $\mathbb{D}$. -/
theorem scalarModelSpace_orbit_minimal_iff {k : ℕ}
    {u : TauCeti.hardyMultiplierAlgebra} (hu : u = 0 ∨ TauCeti.IsInnerMultiplier u.1)
    (f : Fin (k + 1) → TauCeti.hardyMultiplierAlgebra)
    (g : Fin (k + 1) → vecModelSpace (scalarHInftyMatrix u))
    (hg : ∀ j : Fin (k + 1), (g j : FinHardySpace 1) =
        (vecModelSpace (scalarHInftyMatrix u)).starProjection
          (hInftyMatrixCol (rowHInftyMatrix f) j)) :
    ((∃ A B : ℝ,
        IsHilbertFrame ℂ (unilateralOrbit (vecCompressedShift (scalarHInftyMatrix u)) g) A B) ∧
      ∀ j₀ : Fin (k + 1), ¬ ∃ A B : ℝ, IsHilbertFrame ℂ
        (unilateralOrbit (vecCompressedShift (scalarHInftyMatrix u)) (g ∘ j₀.succAbove)) A B) ↔
      ((∃ η : ℝ, 0 < η ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1,
          η ^ 2 ≤ (∑ j : Fin (k + 1), ‖evalHInftyDisk (f j) z‖ ^ 2) +
            ‖evalHInftyDisk u z‖ ^ 2) ∧
        ∀ j₀ : Fin (k + 1), ¬ ∃ η : ℝ, 0 < η ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1,
          η ^ 2 ≤ (∑ s : Fin k, ‖evalHInftyDisk (f (j₀.succAbove s)) z‖ ^ 2) +
            ‖evalHInftyDisk u z‖ ^ 2) :=
  and_congr (scalarModelSpace_orbit_isHilbertFrame_iff hu f g hg)
    (forall_congr' fun j₀ ↦ scalarModelSpace_orbit_not_isHilbertFrame_extract_iff hu f g hg j₀)

end Papers.arxiv_2203_01301
