module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chase Bender, Debraj Chakrabarti,
   "Polarization identities", arXiv:2204.12014, https://arxiv.org/abs/2204.12014, DOI:
   https://doi.org/10.1016/j.laa.2023.02.006. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_12014.Moments
public import Papers.arxiv_2204_12014.Semisimplicity

import PaperLib.MeasureTheory.Group.CompactSemidirectHaar

/-!
# Matrix Second Moments, Division Algebras, and Unconditioned Prepolarization

Formalization of the unconditioned Section 3.1–3.2 identities (`\ref{prop-secondmoment}`,
`\ref{eq-mu2inv}`, `\ref{prop-computation}`), Proposition 2.7 (`\ref{prop-kappa2}`), and
Section 3.3 matrix and product second-moment formulas (`\ref{prop-2ndmoment}`,
`\ref{eq-gammaMnA}`, `\ref{eq-mu2mnd}`) from Chase Bender and Debraj Chakrabarti,
*Polarization identities* (`arXiv:2204.12014`).

## Main declarations

* `Papers.arxiv_2204_12014.unitaryMoment_two_eq_algebraSecondMoment`,
  `Papers.arxiv_2204_12014.haarIntegral_mul_self_mul_eq_star_mul_algebraSecondMoment`,
  `Papers.arxiv_2204_12014.prepolarization_identity`
* `Papers.arxiv_2204_12014.isPolarizable_realDivAlgTag`,
  `Papers.arxiv_2204_12014.isPolarizing_matrix_realDivAlgTag`,
  `Papers.arxiv_2204_12014.isPolarizable_matrix_realDivAlgTag`,
  `Papers.arxiv_2204_12014.isPolarizable_pi_matrix_realDivAlgTag`
* `Papers.arxiv_2204_12014.isPolarizable_matrix`,
  `Papers.arxiv_2204_12014.algebraSecondMoment_matrix`,
  `Papers.arxiv_2204_12014.algebraSecondMoment_matrix_realDivAlgTag`,
  `Papers.arxiv_2204_12014.algebraSecondMoment_pi`

## Source correspondence

* `polarization.tex` (`arXiv:2204.12014`):
  - Proposition `\label{prop-secondmoment}` / `\label{eq-alphastargamma}` / `\label{eq-mu2inv}`
    (lines 938–980) and Proposition `\label{prop-computation}` / `\label{eq-prepol}`
    (lines 984–1013).
  - Proposition `\label{prop-kappa2}` (lines 869–887).
  - Proposition `\label{prop-2ndmoment}` / `\label{eq-gammaMnA}` (lines 1018–1072) and
    Proposition `\label{eq-mu2mnd}` (lines 1074–1100).

## Formalization Notes

None.
-/

public section

open MeasureTheory Set Topology
open scoped Matrix Quaternion

namespace Papers.arxiv_2204_12014

/-! ### 1. Unconditioned second moment and prepolarization -/

section UnconditionedMoments

/-- **Equation `\ref{eq-mu2inv}`**: for any compact generating subgroup `G ≤ unitary A`,
`\mu_2(G) = \mu_2(\mathfrak{A})`, without an explicit `[CompactSpace (unitary A)]` hypothesis. -/
theorem unitaryMoment_two_eq_algebraSecondMoment {A : Type*}
    [Ring A] [StarRing A] [Algebra ℝ A] [StarModule ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    {G : Subgroup (unitary A)} [CompactSpace G] (hG : GeneratesStarAlgebra G) :
    unitaryMoment G 2 = algebraSecondMoment A := by
  have _ : CompactSpace (unitary A) :=
    ((isPolarizable_def A).mp (isPolarizable_of_generatesStarAlgebra G hG)).1
  exact unitaryMoment_two_eq_algebraSecondMoment_of_compactSpace hG

/-- **Proposition 3.3 (`\ref{prop-secondmoment}`, `\ref{eq-alphastargamma}`)**: for any compact
generating subgroup `G ≤ unitary A` and `α : A`, `\int_G g \alpha g\,dg = \alpha^* \mu_2(A)`. -/
theorem haarIntegral_mul_self_mul_eq_star_mul_algebraSecondMoment {A : Type*}
    [Ring A] [StarRing A] [Algebra ℝ A] [StarModule ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    {G : Subgroup (unitary A)} [CompactSpace G] (hG : GeneratesStarAlgebra G) (α : A) :
    @haarIntegral G _ _ (by have _ := isTopologicalGroup_unitary A; infer_instance) _ A _ _ _
      (fun g : G ↦ (g.1 : A) * α * (g.1 : A)) =
      star α * algebraSecondMoment A := by
  rw [haarIntegral_mul_self_mul_eq_star_mul_unitaryMoment hG α,
    unitaryMoment_two_eq_algebraSecondMoment hG]

/-- **Proposition 3.4 (`\ref{prop-computation}`, `\ref{eq-prepol}`)**: for any compact generating
subgroup `G ≤ unitary A` and Hermitian form `Q : X → X → A`,
`\int_G Q(x + gy, x + gy) g\,dg = (Q(x, x) + Q(y, y)) \mu_1(G) + Q(x, y)(1 + \mu_2(A))`. -/
theorem prepolarization_identity {A X : Type*}
    [Ring A] [StarRing A] [Algebra ℝ A] [StarModule ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    [AddCommGroup X] [Module A X]
    {G : Subgroup (unitary A)} [CompactSpace G] (hG : GeneratesStarAlgebra G)
    {Q : X → X → A} (hQ : IsHermitianForm Q) (x y : X) :
    @haarIntegral G _ _ (by have _ := isTopologicalGroup_unitary A; infer_instance) _ A _ _ _
      (fun g : G ↦ Q (x + (g.1 : A) • y) (x + (g.1 : A) • y) * (g.1 : A)) =
      (Q x x + Q y y) * unitaryMoment G 1 + Q x y * (1 + algebraSecondMoment A) := by
  have _ : CompactSpace (unitary A) :=
    ((isPolarizable_def A).mp (isPolarizable_of_generatesStarAlgebra G hG)).1
  exact prepolarization_of_compactSpace hG hQ x y

end UnconditionedMoments

/-! ### 2. Polarizability of division algebras, matrix algebras, and direct sums -/

section Proposition27

private lemma mem_unitary_quaternion_coords {a b c d : ℝ}
    (h : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1) : (⟨a, b, c, d⟩ : ℍ[ℝ]) ∈ unitary ℍ[ℝ] := by
  rw [mem_unitary_iff_mul_star_eq_one]
  ext <;> simp <;> linarith

private lemma isPolarizable_real : IsPolarizable ℝ := by
  rw [isPolarizable_def]
  refine ⟨compactSpace_unitary_real, (generatesStarAlgebra_iff_span_eq_top _).mpr ?_⟩
  refine eq_top_iff.mpr fun x _ ↦ ?_
  have h1 : (1 : ℝ) ∈ Subtype.val '' ((⊤ : Subgroup (unitary ℝ)) : Set (unitary ℝ)) :=
    ⟨1, trivial, rfl⟩
  rw [show x = x • (1 : ℝ) by simp]
  exact Submodule.smul_mem _ x (Submodule.subset_span h1)

private lemma isPolarizable_complex : IsPolarizable ℂ := by
  rw [isPolarizable_def]
  refine ⟨compactSpace_unitary_complex, (generatesStarAlgebra_iff_span_eq_top _).mpr ?_⟩
  refine eq_top_iff.mpr fun z _ ↦ ?_
  have h1 : (1 : ℂ) ∈ Subtype.val '' ((⊤ : Subgroup (unitary ℂ)) : Set (unitary ℂ)) :=
    ⟨1, trivial, rfl⟩
  have hI : Complex.I ∈ Subtype.val '' ((⊤ : Subgroup (unitary ℂ)) : Set (unitary ℂ)) :=
    ⟨⟨Complex.I, by rw [mem_unitary_iff_mul_star_eq_one]; simp⟩, trivial, rfl⟩
  rw [show z = z.re • (1 : ℂ) + z.im • Complex.I by apply Complex.ext <;> simp]
  exact Submodule.add_mem _ (Submodule.smul_mem _ z.re (Submodule.subset_span h1))
    (Submodule.smul_mem _ z.im (Submodule.subset_span hI))

private lemma isPolarizable_quaternion : IsPolarizable ℍ[ℝ] := by
  rw [isPolarizable_def]
  refine ⟨compactSpace_unitary_quaternion, (generatesStarAlgebra_iff_span_eq_top _).mpr ?_⟩
  refine eq_top_iff.mpr fun x _ ↦ ?_
  let q1 : ℍ[ℝ] := ⟨1, 0, 0, 0⟩
  let qI : ℍ[ℝ] := ⟨0, 1, 0, 0⟩
  let qJ : ℍ[ℝ] := ⟨0, 0, 1, 0⟩
  let qK : ℍ[ℝ] := ⟨0, 0, 0, 1⟩
  have hmem : ∀ q : ℍ[ℝ], q ∈ unitary ℍ[ℝ] →
      q ∈ Subtype.val '' ((⊤ : Subgroup (unitary ℍ[ℝ])) : Set (unitary ℍ[ℝ])) :=
    fun q hq ↦ ⟨⟨q, hq⟩, trivial, rfl⟩
  have h1 := hmem q1 (mem_unitary_quaternion_coords (by norm_num))
  have hI := hmem qI (mem_unitary_quaternion_coords (by norm_num))
  have hJ := hmem qJ (mem_unitary_quaternion_coords (by norm_num))
  have hK := hmem qK (mem_unitary_quaternion_coords (by norm_num))
  rw [show x = x.re • q1 + x.imI • qI + x.imJ • qJ + x.imK • qK by
    ext <;> simp [q1, qI, qJ, qK]]
  refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_
  · exact Submodule.smul_mem _ x.re (Submodule.subset_span h1)
  · exact Submodule.smul_mem _ x.imI (Submodule.subset_span hI)
  · exact Submodule.smul_mem _ x.imJ (Submodule.subset_span hJ)
  · exact Submodule.smul_mem _ x.imK (Submodule.subset_span hK)

/-- Each of the three real division `$*$-algebras` (`ℝ`, `ℂ`, `ℍ[ℝ]`) is polarizable
(Proposition 2.7, `\ref{prop-kappa2}`). -/
theorem isPolarizable_realDivAlgTag (d : RealDivAlgTag) : IsPolarizable d.Carrier :=
  match d with
  | .real => isPolarizable_real
  | .complex => isPolarizable_complex
  | .quaternion => isPolarizable_quaternion

/-- Every matrix `$*$-algebra` `Matrix (Fin n) (Fin n) A` over a polarizable algebra `A`
with induced conjugate-transpose involution is polarizable. -/
theorem isPolarizable_matrix {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A] [StarModule ℝ A]
    [FiniteDimensional ℝ A] [TopologicalSpace A] [IsModuleTopology ℝ A]
    (hA : IsPolarizable A) (n : ℕ) :
    IsPolarizable (Matrix (Fin n) (Fin n) A) := by
  have _ : MulAction.IsPretransitive (⊤ : Subgroup (Equiv.Perm (Fin n))) (Fin n) :=
    ⟨fun i j ↦ ⟨⟨Equiv.swap i j, trivial⟩, Equiv.swap_apply_left i j⟩⟩
  exact (isPolarizing_diagPermSubgroup (A := A) ⊤ ⊤ (isPolarizing_top hA)).isPolarizable

/-- For each real division `$*$-algebra` `d.Carrier` and `n : ℕ`, the signed permutation
subgroup `diagPermSubgroup ⊤ ⊤` is polarizing in `Matrix (Fin n) (Fin n) d.Carrier`. -/
theorem isPolarizing_matrix_realDivAlgTag (d : RealDivAlgTag) (n : ℕ) :
    IsPolarizing (diagPermSubgroup (⊤ : Subgroup (unitary d.Carrier))
      (⊤ : Subgroup (Equiv.Perm (Fin n)))) := by
  have _ : MulAction.IsPretransitive (⊤ : Subgroup (Equiv.Perm (Fin n))) (Fin n) :=
    ⟨fun i j ↦ ⟨⟨Equiv.swap i j, trivial⟩, Equiv.swap_apply_left i j⟩⟩
  exact isPolarizing_diagPermSubgroup ⊤ ⊤ (isPolarizing_top (isPolarizable_realDivAlgTag d))

/-- Every matrix `$*$-algebra` over `ℝ`, `ℂ`, or `ℍ[ℝ]` with conjugate-transpose involution is
polarizable (Proposition 2.7, `\ref{prop-kappa2}`). -/
theorem isPolarizable_matrix_realDivAlgTag (d : RealDivAlgTag) (n : ℕ) :
    IsPolarizable (Matrix (Fin n) (Fin n) d.Carrier) :=
  (isPolarizing_matrix_realDivAlgTag d n).isPolarizable

/-- **Proposition 2.7 (`\ref{prop-kappa2}`)**: any real `$*$-algebra` `$*$-isomorphic` to a finite
direct sum of matrix algebras over `ℝ`, `ℂ`, and `ℍ[ℝ]` with conjugate-transpose involution is
polarizable. -/
theorem isPolarizable_pi_matrix_realDivAlgTag {N : ℕ} (n : Fin N → ℕ)
    (d : Fin N → RealDivAlgTag) {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A]
    [StarModule ℝ A] [TopologicalSpace A] [IsModuleTopology ℝ A]
    (e : A ≃⋆ₐ[ℝ] ∀ j, Matrix (Fin (n j)) (Fin (n j)) (d j).Carrier) :
    IsPolarizable A := by
  have hpi : IsPolarizable (∀ j, Matrix (Fin (n j)) (Fin (n j)) (d j).Carrier) :=
    (isPolarizable_pi_iff _).mp fun j ↦ isPolarizable_matrix_realDivAlgTag (d j) (n j)
  exact hpi.of_starAlgEquiv e.symm

end Proposition27

/-! ### 3. Second moments of matrix and product algebras -/

section MatrixAndProductMoments

private lemma fin_add_assoc {n : ℕ} (a b c : Fin n) : a + (b + c) = (a + b) + c := by
  refine Fin.ext ?_
  simp only [Fin.val_add]
  rw [Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]

private lemma fin_ofNat_add {n : ℕ} [NeZero n] (a b : ℕ) :
    Fin.ofNat n a + Fin.ofNat n b = Fin.ofNat n (a + b) := by
  refine Fin.ext ?_
  simp only [Fin.val_add, Fin.val_ofNat]
  rw [Nat.add_mod_mod, Nat.mod_add_mod]

private lemma addLeft_one_pow_apply {n : ℕ} [NeZero n] (k : ℕ) (i : Fin n) :
    ((Equiv.addLeft (1 : Fin n)) ^ k) i = Fin.ofNat n k + i := by
  induction k with
  | zero =>
    refine Fin.ext ?_
    simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih]
    change 1 + (Fin.ofNat n k + i) = Fin.ofNat n (k + 1) + i
    have h1 : (1 : Fin n) = Fin.ofNat n 1 := Fin.ext (by simp)
    rw [fin_add_assoc, h1, fin_ofNat_add, Nat.add_comm 1 k]

private lemma isPretransitive_zpowers_addLeft (n : ℕ) [NeZero n] :
    MulAction.IsPretransitive (Subgroup.zpowers (Equiv.addLeft (1 : Fin n))) (Fin n) := by
  refine ⟨fun i j ↦ ?_⟩
  refine ⟨⟨(Equiv.addLeft (1 : Fin n)) ^ (n - i.val + j.val), Subgroup.pow_mem
    (Subgroup.zpowers (Equiv.addLeft (1 : Fin n))) (Subgroup.mem_zpowers _) _⟩, ?_⟩
  change ((Equiv.addLeft (1 : Fin n)) ^ (n - i.val + j.val)) i = j
  rw [addLeft_one_pow_apply]
  refine Fin.ext ?_
  simp only [Fin.val_add, Fin.val_ofNat]
  rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm j.val i.val, ← Nat.add_assoc,
    Nat.sub_add_cancel i.isLt.le, Nat.add_mod_left, Nat.mod_eq_of_lt j.isLt]

private def equivZpowersAddLeft (n : ℕ) [NeZero n] :
    Fin n ≃ Subgroup.zpowers (Equiv.addLeft (1 : Fin n)) where
  toFun k := ⟨(Equiv.addLeft (1 : Fin n)) ^ k.val, Subgroup.pow_mem
    (Subgroup.zpowers (Equiv.addLeft (1 : Fin n))) (Subgroup.mem_zpowers _) k.val⟩
  invFun h := (h.1 : Equiv.Perm (Fin n)) 0
  left_inv k := by
    dsimp only
    rw [addLeft_one_pow_apply]
    exact Fin.ext (by simp)
  right_inv h := by
    apply Subtype.ext
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp h.2
    refine Equiv.ext fun i ↦ ?_
    change ((Equiv.addLeft (1 : Fin n)) ^ ((h.1 : Equiv.Perm (Fin n)) 0).val) i = h.1 i
    rw [addLeft_one_pow_apply]
    have hofNat : Fin.ofNat n ((h.1 : Equiv.Perm (Fin n)) 0).val = h.1 0 :=
      Fin.ext (by simp)
    rw [hofNat]
    cases m with
    | ofNat r =>
      have hm' : (Equiv.addLeft (1 : Fin n)) ^ r = h.1 := by
        simpa [Int.ofNat_eq_natCast] using hm
      rw [← hm', addLeft_one_pow_apply, addLeft_one_pow_apply, add_zero]
    | negSucc r =>
      have hm' : ((Equiv.addLeft (1 : Fin n)) ^ (r + 1))⁻¹ = h.1 := by
        simpa [zpow_negSucc] using hm
      rw [← hm']
      symm
      rw [Equiv.Perm.inv_eq_iff_eq, addLeft_one_pow_apply, fin_add_assoc]
      have h0 : ((Equiv.addLeft (1 : Fin n)) ^ (r + 1))
          (((Equiv.addLeft (1 : Fin n)) ^ (r + 1))⁻¹ 0) = 0 := by simp
      rw [addLeft_one_pow_apply] at h0
      rw [h0]
      exact Fin.ext (by simp)

private lemma permMatrix_injective {A : Type*} [Ring A] [Nontrivial A] {n : ℕ} :
    Function.Injective (permMatrix A (n := n)) := by
  intro σ τ h
  refine Equiv.ext fun i ↦ ?_
  by_contra hne
  have h1 : permMatrix A σ (σ i) i = 1 := by simp [permMatrix_apply]
  have h2 : permMatrix A τ (σ i) i = 0 := by
    rw [permMatrix_apply]
    exact ite_eq_right_iff.mpr fun hc ↦ absurd hc hne
  exact one_ne_zero (h1.symm.trans ((congrFun (congrFun h (σ i)) i).trans h2))

private lemma diag_mul_permMatrix_sq_zero_zero {A : Type*} [Ring A] {n : ℕ} [NeZero n]
    (d : Fin n → A) (τ : Equiv.Perm (Fin n)) :
    ((Matrix.diagonal d * permMatrix A τ) ^ 2) 0 0 =
      if τ (τ 0) = 0 then d 0 * d (τ 0) else 0 := by
  have hentry : ∀ i j : Fin n,
      (Matrix.diagonal d * permMatrix A τ) i j = if i = τ j then d i else 0 := by
    intro i j
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, permMatrix_apply]
    rw [Finset.sum_eq_single i]
    · by_cases hij : i = τ j <;> simp [hij]
    · intro k _ hk; simp [Ne.symm hk]
    · simp
  rw [sq, Matrix.mul_apply]
  simp_rw [hentry]
  rw [Finset.sum_eq_single (τ 0)]
  · by_cases h0 : τ (τ 0) = 0
    · simp [h0]
    · simp [h0, Ne.symm h0]
  · intro m _ hm; simp [hm]
  · simp

private lemma matrix_eq_smul_one_of_comm {A : Type*} [Ring A] {n : ℕ} [NeZero n]
    {M : Matrix (Fin n) (Fin n) A}
    (hcomm : ∀ N : Matrix (Fin n) (Fin n) A, N * M = M * N) :
    M = (M 0 0) • (1 : Matrix (Fin n) (Fin n) A) := by
  have hL : ∀ a b c : Fin n, (Matrix.single a b (1 : A) * M) a c = M b c := by
    intro a b c
    simp only [Matrix.mul_apply, Matrix.single_apply]
    rw [Finset.sum_eq_single b]
    · simp
    · intro k _ hk; simp [hk.symm]
    · simp
  have hR : ∀ a b d c : Fin n, (M * Matrix.single a b (1 : A)) d c =
      if c = b then M d a else 0 := by
    intro a b d c
    simp only [Matrix.mul_apply, Matrix.single_apply]
    rw [Finset.sum_eq_single a]
    · by_cases hcb : c = b
      · simp [hcb]
      · simp [hcb, Ne.symm hcb]
    · intro k _ hk; simp [hk.symm]
    · simp
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    have heq := congrFun (congrFun (hcomm (Matrix.single 0 i 1)) 0) i
    rw [hL 0 i i, hR 0 i 0 i] at heq
    simp [heq]
  · have heq := congrFun (congrFun (hcomm (Matrix.single i i 1)) i) j
    rw [hL i i j, hR i i i j] at heq
    simp only [Ne.symm hij, ↓reduceIte] at heq
    simp [hij, heq]

private lemma integral_unitary_mul_coord_eq_zero {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A]
    [StarModule ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A] [IsModuleTopology ℝ A]
    (hA : IsPolarizable A) {n : ℕ} [NeZero n] (j : Fin n) (hj : j ≠ 0) (ψ : A →ₗ[ℝ] ℝ) :
    @haarIntegral (Fin n → unitary A) _ _
      (by have _ := isTopologicalGroup_unitary A; infer_instance)
      (@Pi.compactSpace (Fin n) (fun _ ↦ unitary A) _ (fun _ ↦ ((isPolarizable_def A).mp hA).1))
      ℝ _ _ _ (fun d : Fin n → unitary A ↦ ψ ((d 0 : A) * (d j : A))) = 0 := by
  have _ : CompactSpace (unitary A) := ((isPolarizable_def A).mp hA).1
  have _ : IsTopologicalGroup (unitary A) := isTopologicalGroup_unitary A
  have _ : IsTopologicalRing A := isTopologicalRing_of_isModuleTopology A
  have _ : ContinuousAdd A := IsModuleTopology.toContinuousAdd ℝ A
  have hψ : Continuous ψ := IsModuleTopology.continuous_of_linearMap ψ
  have hint_top : haarIntegral (unitary A) (fun u : unitary A ↦ (u : A)) = 0 := by
    have hpol := (isPolarizing_iff (⊤ : Subgroup (unitary A))).mp (isPolarizing_top hA)
    rcases hpol with ⟨hcompTop, _, hzero⟩
    let eTop : (⊤ : Subgroup (unitary A)) ≃ₜ* unitary A :=
      { Subgroup.topEquiv with
        continuous_toFun := continuous_subtype_val
        continuous_invFun := continuous_id.subtype_mk _ }
    rw [← haarIntegral_continuousMulEquiv eTop (fun u : unitary A ↦ (u : A))]
    exact hzero
  let F : unitary A → (Fin n → unitary A) → ℝ :=
    fun γ d ↦ ψ (((γ : A) * (d 0 : A)) * (d j : A))
  have hF_cont : Continuous F.uncurry := by
    have hcγ : Continuous fun p : unitary A × (Fin n → unitary A) ↦ (p.1 : A) :=
      continuous_subtype_val.comp continuous_fst
    have hc0 : Continuous fun p : unitary A × (Fin n → unitary A) ↦ (p.2 0 : A) :=
      continuous_subtype_val.comp ((continuous_apply 0).comp continuous_snd)
    have hcj : Continuous fun p : unitary A × (Fin n → unitary A) ↦ (p.2 j : A) :=
      continuous_subtype_val.comp ((continuous_apply j).comp continuous_snd)
    exact hψ.comp ((hcγ.mul hc0).mul hcj)
  let I : ℝ := haarIntegral (Fin n → unitary A) (fun d ↦ ψ ((d 0 : A) * (d j : A)))
  calc I
      = haarIntegral (unitary A) (fun _ : unitary A ↦ I) := (haarIntegral_const _ _).symm
    _ = haarIntegral (unitary A) (fun γ ↦ haarIntegral (Fin n → unitary A) (F γ)) := by
          congr 1; funext γ
          have htr := haarIntegral_mul_left (Fin n → unitary A)
            (Function.update (1 : Fin n → unitary A) 0 γ)
            (fun d ↦ ψ ((d 0 : A) * (d j : A)))
          dsimp only [I]
          rw [← htr]
          congr 1; funext d
          simp [F, hj]
    _ = haarIntegral (Fin n → unitary A) (fun d ↦ haarIntegral (unitary A) (fun γ ↦ F γ d)) :=
          haarIntegral_haarIntegral_swap hF_cont
    _ = haarIntegral (Fin n → unitary A) (fun _ ↦ (0 : ℝ)) := by
          congr 1; funext d
          let T : A →ₗ[ℝ] ℝ := ψ.comp (LinearMap.mulRight ℝ ((d 0 : A) * (d j : A)))
          have hT : (fun γ : unitary A ↦ F γ d) = fun γ : unitary A ↦ T (γ : A) := by
            funext γ; simp [F, T, mul_assoc]
          rw [hT, ← map_haarIntegral T continuous_subtype_val, hint_top, map_zero]
    _ = 0 := haarIntegral_zero _

/-- **Proposition 3.5 (`\ref{prop-2ndmoment}`, `\ref{eq-gammaMnA}`)**: for any polarizable
real `$*$-algebra` `(A, *)` and `n : ℕ` (`[NeZero n]`),
`\mu_2(M_n(\mathfrak{A})) = \frac{1}{n} \mu_2(\mathfrak{A}) I_n`. -/
theorem algebraSecondMoment_matrix {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A]
    [StarModule ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A] [IsModuleTopology ℝ A]
    (hA : IsPolarizable A) (n : ℕ) [NeZero n] :
    algebraSecondMoment (Matrix (Fin n) (Fin n) A) =
      ((n : ℝ)⁻¹ • algebraSecondMoment A) • (1 : Matrix (Fin n) (Fin n) A) := by
  rcases subsingleton_or_nontrivial A with _ | _
  · exact Subsingleton.elim _ _
  have _ : CompactSpace (unitary A) := ((isPolarizable_def A).mp hA).1
  have _ := t2Space_of_isModuleTopology A
  have _ := secondCountableTopology_of_isModuleTopology A
  have _ := isTopologicalGroup_unitary A
  have _ := isTopologicalRing_of_isModuleTopology A
  have _ : ContinuousAdd A := IsModuleTopology.toContinuousAdd ℝ A
  have _ : ContinuousAdd (Matrix (Fin n) (Fin n) A) := IsModuleTopology.toContinuousAdd ℝ _
  have _ := isTopologicalGroup_unitary (Matrix (Fin n) (Fin n) A)
  let σ : Equiv.Perm (Fin n) := Equiv.addLeft (1 : Fin n)
  let H : Subgroup (Equiv.Perm (Fin n)) := Subgroup.zpowers σ
  have _ : MulAction.IsPretransitive H (Fin n) := isPretransitive_zpowers_addLeft n
  let K := diagPermSubgroup (⊤ : Subgroup (unitary A)) H
  have hK_pol : IsPolarizing K := isPolarizing_diagPermSubgroup ⊤ H (isPolarizing_top hA)
  rcases (isPolarizing_iff K).mp hK_pol with ⟨hcomp_K, hspan_K, _⟩
  have _ : CompactSpace K := hcomp_K
  have hgen_K : GeneratesStarAlgebra K := (generatesStarAlgebra_iff_span_eq_top K).mpr hspan_K
  have hpolM : IsPolarizable (Matrix (Fin n) (Fin n) A) :=
    isPolarizable_of_generatesStarAlgebra K hgen_K
  have _ : CompactSpace (unitary (Matrix (Fin n) (Fin n) A)) :=
    ((isPolarizable_def _).mp hpolM).1
  have hmom : algebraSecondMoment (Matrix (Fin n) (Fin n) A) = unitaryMoment K 2 :=
    (unitaryMoment_two_eq_algebraSecondMoment hgen_K).symm
  have hcenter : algebraSecondMoment (Matrix (Fin n) (Fin n) A) =
      ((algebraSecondMoment (Matrix (Fin n) (Fin n) A)) 0 0) •
        (1 : Matrix (Fin n) (Fin n) A) := by
    refine matrix_eq_smul_one_of_comm fun M ↦ ?_
    rw [hmom]
    exact unitaryMoment_commute_of_generatesStarAlgebra hgen_K 2 M
  rw [hcenter]
  congr 1
  rw [hmom]
  let b := Module.finBasis ℝ A
  apply b.equivFun.injective
  ext i
  let ψ : A →ₗ[ℝ] ℝ := (LinearMap.proj i).comp b.equivFun.toLinearMap
  change ψ ((unitaryMoment K 2) 0 0) = ψ ((n : ℝ)⁻¹ • algebraSecondMoment A)
  let eval₀₀ : Matrix (Fin n) (Fin n) A →ₗ[ℝ] A :=
    { toFun := fun M ↦ M 0 0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let φ : Matrix (Fin n) (Fin n) A →ₗ[ℝ] ℝ := ψ.comp eval₀₀
  have hcont_K : Continuous (fun k : K ↦ (k.1 : Matrix (Fin n) (Fin n) A) ^ 2) :=
    (continuous_subtype_val.comp continuous_subtype_val).pow 2
  have hLHS : ψ ((unitaryMoment K 2) 0 0) =
      @haarIntegral K _ _ inferInstance hcomp_K ℝ _ _ _
        (fun k : K ↦ φ ((k.1 : Matrix (Fin n) (Fin n) A) ^ 2)) := by
    rw [unitaryMoment_def]
    exact map_haarIntegral φ hcont_K
  rw [hLHS]
  let N' : Subgroup K := (diagUnitarySubgroup (⊤ : Subgroup (unitary A)) n).subgroupOf K
  let P' : Subgroup K := (permMatrixSubgroup A H).subgroupOf K
  have hN'_normal : N'.Normal := ⟨by
    rintro ⟨d, _⟩ hd ⟨k, hkK⟩
    rcases (mem_diagPermSubgroup_iff ⊤ H k).mp hkK with ⟨d₀, hd₀, p₀, hp₀, rfl⟩
    have h2 := (diagUnitarySubgroup (⊤ : Subgroup (unitary A)) n).mul_mem
      ((diagUnitarySubgroup (⊤ : Subgroup (unitary A)) n).mul_mem hd₀
        (conj_permMatrix_mem_diagUnitarySubgroup ⊤ H hd hp₀))
      ((diagUnitarySubgroup (⊤ : Subgroup (unitary A)) n).inv_mem hd₀)
    have heq : (d₀ * p₀) * d * (d₀ * p₀)⁻¹ = d₀ * (p₀ * d * p₀⁻¹) * d₀⁻¹ := by group
    change (d₀ * p₀) * d * (d₀ * p₀)⁻¹ ∈ diagUnitarySubgroup (⊤ : Subgroup (unitary A)) n
    rwa [heq]⟩
  have hinf : N' ⊓ P' = ⊥ := eq_bot_iff.mpr fun ⟨u, _⟩ ⟨huN, huP⟩ ↦ Subtype.ext (by
    have hu : u ∈ diagUnitarySubgroup (⊤ : Subgroup (unitary A)) n ⊓ permMatrixSubgroup A H :=
      ⟨huN, huP⟩
    rwa [diagUnitarySubgroup_inf_permMatrixSubgroup_eq_bot] at hu)
  have hsup : N' ⊔ P' = ⊤ := eq_top_iff.mpr fun ⟨u, huK⟩ _ ↦ by
    rcases (mem_diagPermSubgroup_iff ⊤ H u).mp huK with ⟨d, hd, p, hp, rfl⟩
    exact (N' ⊔ P').mul_mem
      (Subgroup.mem_sup_left (show (⟨d, diagUnitarySubgroup_le_diagPermSubgroup ⊤ H hd⟩ : K)
        ∈ N' from hd))
      (Subgroup.mem_sup_right (show (⟨p, permMatrixSubgroup_le_diagPermSubgroup ⊤ H hp⟩ : K)
        ∈ P' from hp))
  let diagU : (Fin n → unitary A) → unitary (Matrix (Fin n) (Fin n) A) := fun d ↦
    ⟨Matrix.diagonal fun k ↦ (d k : A), Unitary.mem_iff.mpr
      ⟨by ext r s; by_cases hrs : r = s <;> simp [star_matrix_eq_transpose_map, hrs,
          Matrix.one_apply],
       by ext r s; by_cases hrs : r = s <;> simp [star_matrix_eq_transpose_map, hrs,
          Matrix.one_apply]⟩⟩
  have hdiagU_mem : ∀ d, diagU d ∈ diagUnitarySubgroup (⊤ : Subgroup (unitary A)) n := fun d ↦
    (mem_diagUnitarySubgroup_iff ⊤ (diagU d)).mpr ⟨fun k ↦ ⟨d k, trivial⟩, rfl⟩
  let eN : (Fin n → unitary A) ≃ₜ* N' :=
    { toFun := fun d ↦ ⟨⟨diagU d, diagUnitarySubgroup_le_diagPermSubgroup ⊤ H (hdiagU_mem d)⟩,
        hdiagU_mem d⟩
      invFun := fun u k ↦ ⟨(u.1.1 : Matrix (Fin n) (Fin n) A) k k, by
        rcases (mem_diagUnitarySubgroup_iff ⊤ u.1.1).mp u.2 with ⟨g, hg⟩
        rw [hg, Matrix.diagonal_apply_eq]
        exact (g k).1.2⟩
      left_inv := fun d ↦ by ext k; simp [diagU]
      right_inv := fun u ↦ by
        apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; ext r s
        rcases (mem_diagUnitarySubgroup_iff ⊤ u.1.1).mp u.2 with ⟨g, hg⟩
        by_cases hrs : r = s <;> simp [diagU, hg, hrs]
      map_mul' := fun d₁ d₂ ↦ by
        apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; ext r s
        by_cases hrs : r = s <;> simp [diagU, hrs]
      continuous_toFun := by
        refine (((continuous_matrix fun r s ↦ ?_).subtype_mk _).subtype_mk _).subtype_mk _
        by_cases hrs : r = s
        · subst hrs; simp only [Matrix.diagonal_apply_eq]
          exact continuous_subtype_val.comp (continuous_apply r)
        · simp only [Matrix.diagonal_apply_ne _ hrs]; exact continuous_const
      continuous_invFun := continuous_pi fun k ↦ ((Continuous.matrix_elem
        (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val)) k
          k).subtype_mk _) }
  have _ : CompactSpace (Fin n → unitary A) := Pi.compactSpace
  have _ : CompactSpace N' := eN.toHomeomorph.compactSpace
  let eH := equivZpowersAddLeft n
  let eHP : H ≃ P' :=
    { toFun := fun τ ↦ ⟨⟨permMatrixUnitaryHom A n τ.1,
        permMatrixSubgroup_le_diagPermSubgroup ⊤ H
          ((mem_permMatrixSubgroup_iff A H _).mpr
            ⟨τ.1, τ.2, coe_permMatrixUnitaryHom_apply A n τ.1⟩)⟩,
        (mem_permMatrixSubgroup_iff A H _).mpr
          ⟨τ.1, τ.2, coe_permMatrixUnitaryHom_apply A n τ.1⟩⟩
      invFun := fun p ↦ by
        let σp := Classical.choose ((mem_permMatrixSubgroup_iff A H p.1.1).mp p.2)
        have hσp := Classical.choose_spec ((mem_permMatrixSubgroup_iff A H p.1.1).mp p.2)
        exact ⟨σp, hσp.1⟩
      left_inv := fun τ ↦ by
        apply Subtype.ext
        have hmem : permMatrixUnitaryHom A n τ.1 ∈ permMatrixSubgroup A H :=
          (mem_permMatrixSubgroup_iff A H _).mpr
            ⟨τ.1, τ.2, coe_permMatrixUnitaryHom_apply A n τ.1⟩
        have hspec := Classical.choose_spec ((mem_permMatrixSubgroup_iff A H _).mp hmem)
        exact permMatrix_injective
          ((coe_permMatrixUnitaryHom_apply A n τ.1).symm.trans hspec.2).symm
      right_inv := fun p ↦ by
        apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
        have hspec := Classical.choose_spec ((mem_permMatrixSubgroup_iff A H p.1.1).mp p.2)
        exact (coe_permMatrixUnitaryHom_apply A n _).trans hspec.2.symm }
  let eP : Fin n ≃ P' := eH.trans eHP
  have _ : Fintype P' := Fintype.ofEquiv (Fin n) eP
  have _ : CompactSpace P' := Finite.compactSpace
  have _ : SecondCountableTopology (Matrix (Fin n) (Fin n) A) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → A))
  have _ : SecondCountableTopology (unitary (Matrix (Fin n) (Fin n) A)) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have _ : SecondCountableTopology K := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have _ : SecondCountableTopology P' := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let _ : MeasurableSpace K := borel K
  have _ : BorelSpace K := ⟨rfl⟩
  have hφ_cont : Continuous (fun k : K ↦ φ ((k.1 : Matrix (Fin n) (Fin n) A) ^ 2)) :=
    (IsModuleTopology.continuous_of_linearMap φ).comp hcont_K
  rw [haarIntegral_real_eq, MeasureTheory.integral_haarProb_internalSemidirect N' P' hinf hsup
    (hφ_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  let innerFn : P' → ℝ := fun p ↦
    ∫ d : N', φ ((((d : K) * (p : K)).1 : Matrix (Fin n) (Fin n) A) ^ 2) ∂TauCeti.haarProb N'
  have hinner_eval : ∀ k : Fin n,
      innerFn (eP k) = if k = 0 then ψ (algebraSecondMoment A) else 0 := by
    intro k
    let τ : Equiv.Perm (Fin n) := (eH k).1
    have hτ_diag : ∀ d : Fin n → unitary A,
        ((((eN d : K) * (eP k : K)).1 : Matrix (Fin n) (Fin n) A) ^ 2) 0 0 =
          if τ (τ 0) = 0 then (d 0 : A) * (d (τ 0) : A) else 0 := fun d ↦ by
      have hmat : (((eN d : K) * (eP k : K)).1 : Matrix (Fin n) (Fin n) A) =
          Matrix.diagonal (fun m ↦ (d m : A)) * permMatrix A τ := by
        change ((diagU d : Matrix (Fin n) (Fin n) A)) *
          ((permMatrixUnitaryHom A n τ : unitary (Matrix (Fin n) (Fin n) A)) :
            Matrix (Fin n) (Fin n) A) = _
        rw [coe_permMatrixUnitaryHom_apply]
      rw [hmat]
      exact diag_mul_permMatrix_sq_zero_zero (fun m ↦ (d m : A)) τ
    have hinner_int : innerFn (eP k) =
        haarIntegral (Fin n → unitary A) (fun d ↦
          if τ (τ 0) = 0 then ψ ((d 0 : A) * (d (τ 0) : A)) else 0) := by
      have hN'_eq : innerFn (eP k) =
          haarIntegral N' (fun d' : N' ↦
            φ ((((d' : K) * (eP k : K)).1 : Matrix (Fin n) (Fin n) A) ^ 2)) := by
        dsimp only [innerFn]
        rw [haarIntegral_real_eq]
      rw [hN'_eq, ← haarIntegral_continuousMulEquiv eN
        (fun d' : N' ↦ φ ((((d' : K) * (eP k : K)).1 : Matrix (Fin n) (Fin n) A) ^ 2))]
      congr 1; funext d
      change ψ (((((eN d : K) * (eP k : K)).1 : Matrix (Fin n) (Fin n) A) ^ 2) 0 0) = _
      rw [hτ_diag d]
      split_ifs <;> simp only [map_zero]
    rw [hinner_int]
    have hτ0 : τ 0 = k := by
      change ((Equiv.addLeft (1 : Fin n)) ^ k.val) 0 = k
      rw [addLeft_one_pow_apply]
      exact Fin.ext (by simp)
    by_cases hk : k = 0
    · subst hk
      simp only [↓reduceIte, hτ0]
      have hcont_sq : Continuous (fun u : unitary A ↦ ψ ((u : A) ^ 2)) :=
        (IsModuleTopology.continuous_of_linearMap ψ).comp (continuous_subtype_val.pow 2)
      have hsq : (fun d : Fin n → unitary A ↦ ψ ((d 0 : A) * (d 0 : A))) =
          fun d ↦ ψ ((d 0 : A) ^ 2) := by
        funext d; simp [sq]
      rw [hsq, haarIntegral_pi_eval 0 hcont_sq,
        ← map_haarIntegral ψ (f := fun u : unitary A ↦ (u : A) ^ 2)
          (continuous_subtype_val.pow 2),
        ← algebraSecondMoment_of_compactSpace A]
    · simp only [hk, ↓reduceIte, hτ0]
      by_cases hτk : τ k = 0
      · simp only [hτk, ↓reduceIte]
        exact integral_unitary_mul_coord_eq_zero hA k hk ψ
      · simp [hτk]
  have hP'_eq :
      (∫ p : P', innerFn p ∂TauCeti.haarProb P') = haarIntegral P' innerFn := by
    rw [haarIntegral_real_eq]
  change (∫ p : P', innerFn p ∂TauCeti.haarProb P') = ψ ((n : ℝ)⁻¹ • algebraSecondMoment A)
  rw [hP'_eq, haarIntegral_fintype P', Fintype.card_congr eP.symm, Fintype.card_fin]
  have hsum : (∑ p : P', innerFn p) = ∑ k : Fin n, innerFn (eP k) :=
    (Fintype.sum_equiv eP (fun k ↦ innerFn (eP k)) innerFn (fun _ ↦ rfl)).symm
  rw [hsum]
  simp_rw [hinner_eval]
  simp [Finset.sum_ite_eq']

/-- **Proposition 3.6 (`\ref{eq-mu2mnd}`)**: for each real division `$*$-algebra` `d.Carrier`
and `n : ℕ` with `[NeZero n]`,
`\mu_2(M_n(\mathbb{D})) = \frac{1}{n}(\frac{2}{\dim_\mathbb{R} \mathbb{D}} - 1) I_n`. -/
theorem algebraSecondMoment_matrix_realDivAlgTag (d : RealDivAlgTag) (n : ℕ) [NeZero n] :
    algebraSecondMoment (Matrix (Fin n) (Fin n) d.Carrier) =
      ((n : ℝ)⁻¹ * ((2 : ℝ) / (Module.finrank ℝ d.Carrier : ℝ) - 1)) •
        (1 : Matrix (Fin n) (Fin n) d.Carrier) := by
  rw [algebraSecondMoment_matrix (isPolarizable_realDivAlgTag d) n,
    algebraSecondMoment_realDivAlgTag d]
  ext i j
  rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_smul, smul_mul_assoc, one_mul]

private lemma haarIntegral_pi_eval_dep {ι : Type*} {G : ι → Type*}
    [∀ j, Group (G j)] [∀ j, TopologicalSpace (G j)] [∀ j, IsTopologicalGroup (G j)]
    [∀ j, CompactSpace (G j)] {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [TopologicalSpace V] [IsModuleTopology ℝ V] (k : ι)
    {f : G k → V} (hf : Continuous f) :
    haarIntegral (∀ j, G j) (fun d ↦ f (d k)) = haarIntegral (G k) f := by
  have _ : CompactSpace (∀ j, G j) := Pi.compactSpace
  classical
  let _ : MeasurableSpace (∀ j, G j) := borel _
  have _ : BorelSpace (∀ j, G j) := ⟨rfl⟩
  let _ : MeasurableSpace (G k) := borel _
  have _ : BorelSpace (G k) := ⟨rfl⟩
  have hmap_eq :
      (TauCeti.haarProb (∀ j, G j)).map (fun d : ∀ j, G j ↦ d k) = TauCeti.haarProb (G k) := by
    let μ' : Measure (G k) := (TauCeti.haarProb (∀ j, G j)).map (fun d : ∀ j, G j ↦ d k)
    have hinv : μ'.IsMulLeftInvariant := ⟨fun g ↦ by
      rw [Measure.map_map (continuous_const_mul g).measurable (continuous_apply k).measurable]
      have hcomp : (fun x : G k ↦ g * x) ∘ (fun d : ∀ j, G j ↦ d k) =
          (fun d : ∀ j, G j ↦ d k) ∘
            (fun d : ∀ j, G j ↦ Function.update (1 : ∀ j, G j) k g * d) := by
        ext d; simp
      rw [hcomp, ← Measure.map_map (continuous_apply k).measurable
          (continuous_const_mul (Function.update (1 : ∀ j, G j) k g)).measurable,
        MeasureTheory.map_mul_left_eq_self]⟩
    refine Measure.isMulLeftInvariant_eq_of_measure_univ_eq μ' (TauCeti.haarProb (G k)) ?_
    rw [Measure.map_apply (continuous_apply k).measurable MeasurableSet.univ, Set.preimage_univ,
      measure_univ, measure_univ]
  symm
  rw [eq_haarIntegral_iff (f := fun d : ∀ j, G j ↦ f (d k)) (hf.comp (continuous_apply k))]
  intro φ
  rw [haarIntegral_apply_dual hf φ, haarIntegral_real_eq, haarIntegral_real_eq, ← hmap_eq]
  have _ := IsModuleTopology.toContinuousAdd ℝ V
  exact integral_map (f := fun y : G k ↦ φ (f y)) (continuous_apply k).measurable.aemeasurable
    ((IsModuleTopology.continuous_of_linearMap φ).comp hf).aestronglyMeasurable

/-- The second moment of a finite product of real `$*$-algebras` with compact unitary groups
splits coordinatewise: `algebraSecondMoment (∀ j, A j) j = algebraSecondMoment (A j)`. -/
theorem algebraSecondMoment_pi {N : ℕ} (A : Fin N → Type*)
    [∀ j, Ring (A j)] [∀ j, StarRing (A j)] [∀ j, Algebra ℝ (A j)] [∀ j, StarModule ℝ (A j)]
    [∀ j, FiniteDimensional ℝ (A j)] [∀ j, TopologicalSpace (A j)]
    [∀ j, IsModuleTopology ℝ (A j)] [∀ j, CompactSpace (unitary (A j))] :
    algebraSecondMoment (∀ j, A j) = fun j ↦ algebraSecondMoment (A j) := by
  have _ : ∀ j, IsTopologicalGroup (unitary (A j)) := fun j ↦ isTopologicalGroup_unitary (A j)
  have _ : CompactSpace (∀ j, unitary (A j)) := Pi.compactSpace
  have _ : CompactSpace (unitary (∀ j, A j)) :=
    (piUnitaryContinuousMulEquiv A).toHomeomorph.compactSpace
  have _ : IsTopologicalGroup (unitary (∀ j, A j)) := isTopologicalGroup_unitary (∀ j, A j)
  have _ : IsTopologicalRing (∀ j, A j) := isTopologicalRing_of_isModuleTopology (∀ j, A j)
  ext j
  have hcont : Continuous (fun u : unitary (∀ k, A k) ↦ (u : ∀ k, A k) ^ 2) :=
    continuous_subtype_val.pow 2
  have hcont_j : Continuous (fun v : unitary (A j) ↦ (v : A j) ^ 2) := by
    have _ := isTopologicalRing_of_isModuleTopology (A j)
    exact continuous_subtype_val.pow 2
  rw [algebraSecondMoment_of_compactSpace (∀ k, A k), algebraSecondMoment_of_compactSpace (A j)]
  change (LinearMap.proj (R := ℝ) j)
    (haarIntegral (unitary (∀ k, A k)) (fun u ↦ (u : ∀ k, A k) ^ 2)) = _
  rw [map_haarIntegral (LinearMap.proj (R := ℝ) j) hcont]
  simp only [LinearMap.proj_apply]
  rw [← haarIntegral_continuousMulEquiv (piUnitaryContinuousMulEquiv A)
    (fun u : unitary (∀ k, A k) ↦ ((u : ∀ k, A k) ^ 2) j)]
  have hfun : (fun g : ∀ k, unitary (A k) ↦
      (((piUnitaryContinuousMulEquiv A g : unitary (∀ k, A k)) : ∀ k, A k) ^ 2) j) =
      fun g ↦ (g j : A j) ^ 2 := by
    funext g
    rw [Pi.pow_apply, coe_piUnitaryContinuousMulEquiv_apply]
  rw [hfun]
  exact haarIntegral_pi_eval_dep (G := fun k ↦ unitary (A k)) (V := A j)
    (f := fun v : unitary (A j) ↦ (v : A j) ^ 2) j hcont_j

end MatrixAndProductMoments

end Papers.arxiv_2204_12014
