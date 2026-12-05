module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: ChunJun Cao, Brad Lackey, "Quantum Weight
   Enumerators and Tensor Networks", arXiv:2211.02756, https://arxiv.org/abs/2211.02756, DOI:
   https://doi.org/10.1109/tit.2023.3340503. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_02756.Defs
public import Papers.arxiv_2211_02756.UnitaryRep
public import Papers.arxiv_2211_02756.VectorTensorTraces

/-!
# Local-Unitary Covariance, Equivariance, and Discrete Wigner Commutation

Formalizes local-unitary covariance of tensor and vector enumerators, weighted-trace equivariance,
and commutation of the discrete Wigner transform `Ψ` with `Λ(U)` from Sections 4
(`\label{section:vector}`) and 5 (`\label{section:tensor}`) of ChunJun Cao and Brad Lackey,
*Quantum weight enumerators and tensor networks* (`arXiv:2211.02756`,
`enumerators_journal.tex`) under standard Lean axioms:

* **Local-unitary covariance (`A`)**: `tensorEnumA_localUnitary_conj`,
  `homTensorEnumA_localUnitary_conj` (`\label{theorem:tensor-A-unitary-covariance}`),
  `vectorEnumA_localUnitary_conj`, `homVectorEnumA_localUnitary_conj`
  (`\label{theorem:vector-LU-covariant}`).
* **Weighted-trace equivariance**: `tensorUnitaryRep_comp_tensorWeightedTrace` (Proposition 5.2).
* **Discrete Wigner covariance**: `wignerTransform_comp_unitaryRep`,
  `tensorWignerTransform_comp_tensorUnitaryRep` (`\label{lemma:Wigner-transform-covariance}`
  repaired: `Ψ ∘ Λ(U) = Λ(U) ∘ Ψ`).
* **Local-unitary covariance (`B`)**: `tensorEnumB_localUnitary_conj`,
  `homTensorEnumB_localUnitary_conj`, `vectorEnumB_localUnitary_conj`,
  `homVectorEnumB_localUnitary_conj` (repaired Theorem 4.4 and Corollary 5.1).

## Main declarations

* `Papers.«arxiv-2211.02756».tensorEnumA_localUnitary_conj`,
  `Papers.«arxiv-2211.02756».homTensorEnumA_localUnitary_conj`,
  `Papers.«arxiv-2211.02756».tensorEnumB_localUnitary_conj`,
  `Papers.«arxiv-2211.02756».homTensorEnumB_localUnitary_conj`.
* `Papers.«arxiv-2211.02756».vectorEnumA_localUnitary_conj`,
  `Papers.«arxiv-2211.02756».homVectorEnumA_localUnitary_conj`,
  `Papers.«arxiv-2211.02756».vectorEnumB_localUnitary_conj`,
  `Papers.«arxiv-2211.02756».homVectorEnumB_localUnitary_conj`.
* `Papers.«arxiv-2211.02756».tensorUnitaryRep_comp_tensorWeightedTrace`,
  `Papers.«arxiv-2211.02756».wignerTransform_comp_unitaryRep`,
  `Papers.«arxiv-2211.02756».tensorWignerTransform_comp_tensorUnitaryRep`.

## Source correspondence

* `enumerators_journal.tex`:
  * Section 4 (`\label{section:vector}`): Theorem 4.1 (`\label{theorem:vector-LU-covariant}`,
    lines 358–360), Lemma 4.3 (`\label{lemma:Wigner-transform-covariance}`, lines 483–498),
    Theorem 4.4 (lines 500–512).
  * Section 5 (`\label{section:tensor}`): Theorem 5.1
    (`\label{theorem:tensor-A-unitary-covariance}`, lines 565–588), Proposition 5.2
    (lines 592–618), Corollary 5.1 (lines 675–689).

## Formalization notes

* In `\label{lemma:Wigner-transform-covariance}` (Section 4, lines 484 and 494), expanding
  `Tr[(U† F† U) E (U† F' U) (E')†]` wrote `c_{FG} c^*_{F'G'}` instead of `c^*_{GF} c_{G'F'}`.
  Correcting the indices gives `Ψ ∘ Λ(U) = Λ(U) ∘ Ψ` rather than `Ψ ∘ Λ(U) = Λ(U†) ∘ Ψ`.
* Consequently, in Theorem 4.4 (line 501) and Corollary 5.1 (line 677), `B`-enumerators
  transform covariantly under `Λ(U_j)` and `Λ(U_J)` rather than `Λ(U_j†)` and `Λ(U_J†)`.
-/

public section

noncomputable section

open scoped Kronecker Matrix

namespace Papers.arxiv_2211_02756

open QuantumInformation

private lemma sum_three_swap {α β γ M : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [AddCommMonoid M] (f : α → β → γ → M) :
    ∑ a : α, ∑ b : β, ∑ c : γ, f a b c = ∑ b : β, ∑ c : γ, ∑ a : α, f a b c := by
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private lemma sum_four_comm {α β γ δ M : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [Fintype δ] [AddCommMonoid M] (f : α → β → γ → δ → M) :
    ∑ a : α, ∑ b : β, ∑ c : γ, ∑ d : δ, f a b c d =
      ∑ c : γ, ∑ d : δ, ∑ a : α, ∑ b : β, f a b c d :=
  (Finset.sum_congr rfl fun a _ ↦ sum_three_swap (f a)).trans
    (sum_three_swap fun a c d ↦ ∑ b : β, f a b c d)

private lemma sum_five_swap {α β γ δ ε M : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [Fintype δ] [Fintype ε] [AddCommMonoid M] (F : α → β → γ → δ → ε → M) :
    ∑ a : α, ∑ b : β, ∑ c : γ, ∑ d : δ, ∑ e : ε, F a b c d e =
      ∑ b : β, ∑ c : γ, ∑ d : δ, ∑ e : ε, ∑ a : α, F a b c d e :=
  (Finset.sum_comm (f := fun a b ↦ ∑ c, ∑ d, ∑ e, F a b c d e)).trans <|
    Finset.sum_congr rfl fun _ _ ↦
      (Finset.sum_comm (f := fun a c ↦ ∑ d, ∑ e, F a _ c d e)).trans <|
        Finset.sum_congr rfl fun _ _ ↦ sum_three_swap fun a d e ↦ F a _ _ d e

/-! ### Local-unitary covariance of `A` and `B`, weighted-trace equivariance, and `Ψ` -/

section LocalUnitaryCovariance

section OffLegOrthogonality
variable {κ α ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype α] [DecidableEq α]
  [Fintype ι] [DecidableEq ι]

private lemma unitary_mul_conjTranspose_self' {U : Matrix α α ℂ}
    (hU : U ∈ Matrix.unitaryGroup α ℂ) : U * Uᴴ = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU

private lemma piKronecker_mem_unitaryGroup (U : κ → Matrix.unitaryGroup α ℂ) :
    Matrix.piKronecker (fun s ↦ (U s : Matrix α α ℂ)) ∈ Matrix.unitaryGroup (κ → α) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.piKronecker_conjTranspose,
    Matrix.piKronecker_mul]
  simp_rw [show (fun s ↦ (U s : Matrix α α ℂ) * (U s : Matrix α α ℂ)ᴴ) = fun _ ↦ 1 from
    funext fun s ↦ unitary_mul_conjTranspose_self' (U s).2]
  exact Matrix.piKronecker_one

private lemma opSupport_eq_of_conjCoeff_piKronecker_ne_zero
    {op : ι → Matrix α α ℂ} {idIdx : ι} (hB : IsUnitaryBasis op idIdx)
    (U : κ → Matrix.unitaryGroup α ℂ) {g e : κ → ι}
    (hne : conjCoeff (multiOp op)
      (Matrix.piKronecker fun s ↦ (U s : Matrix α α ℂ)) g e ≠ 0) :
    opSupport idIdx g = opSupport idIdx e := by
  rw [conjCoeff_piKronecker] at hne
  have hs : ∀ s : κ, conjCoeff op (U s) (g s) (e s) ≠ 0 :=
    fun s h0 ↦ hne (Finset.prod_eq_zero (Finset.mem_univ s) h0)
  ext s; simp only [mem_opSupport, ne_eq, not_iff_not]
  refine ⟨fun hg ↦ by_contra fun he ↦ hs s ?_, fun he ↦ by_contra fun hg ↦ hs s ?_⟩
  · rw [hg, conjCoeff_idIdx_left hB (U s).2]; exact ite_eq_right_iff.mpr fun h ↦ absurd h he
  · rw [he, conjCoeff_idIdx_right hB (U s).2]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hg

private lemma opWeight_eq_of_conjCoeff_piKronecker_ne_zero
    {op : ι → Matrix α α ℂ} {idIdx : ι} (hB : IsUnitaryBasis op idIdx)
    (U : κ → Matrix.unitaryGroup α ℂ) {g e : κ → ι}
    (hne : conjCoeff (multiOp op)
      (Matrix.piKronecker fun s ↦ (U s : Matrix α α ℂ)) g e ≠ 0) :
    opWeight idIdx g = opWeight idIdx e := by
  rw [opWeight_def, opWeight_def, opSupport_eq_of_conjCoeff_piKronecker_ne_zero hB U hne]

private lemma sum_star_conjCoeff_piKronecker_smul_weight
    {M : Type*} [AddCommMonoid M] [Module ℂ M] {op : ι → Matrix α α ℂ} (idIdx : ι)
    (hB : IsUnitaryBasis op idIdx) (U : κ → Matrix.unitaryGroup α ℂ) (w : ℕ → M)
    (f f' : κ → ι) :
    let Umat : Matrix (κ → α) (κ → α) ℂ := Matrix.piKronecker fun s ↦ (U s : Matrix α α ℂ)
    ∑ h : κ → ι,
      (star (conjCoeff (multiOp op) Umat f h) * conjCoeff (multiOp op) Umat f' h) •
        w (opWeight idIdx h) = if f = f' then w (opWeight idIdx f) else 0 := by
  intro Umat
  have hterm (h : κ → ι) :
      (star (conjCoeff (multiOp op) Umat f h) * conjCoeff (multiOp op) Umat f' h) •
        w (opWeight idIdx h) =
      (star (conjCoeff (multiOp op) Umat f h) * conjCoeff (multiOp op) Umat f' h) •
        w (opWeight idIdx f) := by
    by_cases hc : conjCoeff (multiOp op) Umat f h = 0
    · simp [hc]
    · rw [opWeight_eq_of_conjCoeff_piKronecker_ne_zero hB U hc]
  simp_rw [hterm, ← Finset.sum_smul]; dsimp only [Umat]
  rw [sum_star_conjCoeff_mul_conjCoeff_right (isUnitaryBasis_multiOp hB)
    (piKronecker_mem_unitaryGroup U)]
  split_ifs <;> simp

private lemma sum_conjCoeff_piKronecker_mul_X_pow
    {op : ι → Matrix α α ℂ} (idIdx : ι) (hB : IsUnitaryBasis op idIdx)
    (U : κ → Matrix.unitaryGroup α ℂ) (f f' : κ → ι) :
    let Umat : Matrix (κ → α) (κ → α) ℂ := Matrix.piKronecker fun s ↦ (U s : Matrix α α ℂ)
    ∑ h : κ → ι,
      (star (conjCoeff (multiOp op) Umat f h) * conjCoeff (multiOp op) Umat f' h) •
        (Polynomial.X (R := ℂ) ^ opWeight idIdx h) =
      if f = f' then Polynomial.X ^ opWeight idIdx f else 0 :=
  sum_star_conjCoeff_piKronecker_smul_weight idIdx hB U
    (fun d ↦ Polynomial.X (R := ℂ) ^ d) f f'

end OffLegOrthogonality

section TensorAndVectorCovariance

private def kernelA {β : Type*} [Fintype β] (M₁ M₂ : Matrix β β ℂ) :
    Matrix β β ℂ →ₗ[ℂ] Matrix β β ℂ →ₗ[ℂ] ℂ where
  toFun X :=
    { toFun := fun Y ↦ (X * M₁).trace * (Y * M₂).trace
      map_add' := fun _ _ ↦ by simp only [Matrix.add_mul, Matrix.trace_add, mul_add]
      map_smul' := fun _ _ ↦ by simp [Matrix.smul_mul]; ring }
  map_add' _ _ := LinearMap.ext fun _ ↦ by simp [add_mul]
  map_smul' _ _ := LinearMap.ext fun _ ↦ by simp [Matrix.smul_mul]; ring

@[simp]
private lemma kernelA_apply {β : Type*} [Fintype β] (M₁ M₂ X Y : Matrix β β ℂ) :
    kernelA M₁ M₂ X Y = (X * M₁).trace * (Y * M₂).trace := by rfl

private def kernelB {β : Type*} [Fintype β] (M₁ M₂ : Matrix β β ℂ) :
    Matrix β β ℂ →ₗ[ℂ] Matrix β β ℂ →ₗ[ℂ] ℂ where
  toFun X :=
    { toFun := fun Y ↦ (X * M₁ * Y * M₂).trace
      map_add' := fun _ _ ↦ by simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun _ _ ↦ by simp [Matrix.mul_smul, Matrix.smul_mul] }
  map_add' _ _ := LinearMap.ext fun _ ↦ by simp [Matrix.add_mul]
  map_smul' _ _ := LinearMap.ext fun _ ↦ by simp [Matrix.smul_mul]

@[simp]
private lemma kernelB_apply {β : Type*} [Fintype β] (M₁ M₂ X Y : Matrix β β ℂ) :
    kernelB M₁ M₂ X Y = (X * M₁ * Y * M₂).trace := by rfl

private lemma trace_conj_mul_conj_left {β : Type*} [Fintype β] (E U M : Matrix β β ℂ) :
    (Eᴴ * (U * M * Uᴴ)).trace = ((Uᴴ * E * U)ᴴ * M).trace := by
  rw [show Eᴴ * (U * M * Uᴴ) = (Eᴴ * U * M) * Uᴴ by simp only [Matrix.mul_assoc],
    Matrix.trace_mul_comm]; simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]

private lemma trace_conj_mul_conj_right {β : Type*} [Fintype β] (E U M : Matrix β β ℂ) :
    (E * (U * M * Uᴴ)).trace = ((Uᴴ * E * U) * M).trace := by
  rw [show E * (U * M * Uᴴ) = (E * U * M) * Uᴴ by simp only [Matrix.mul_assoc],
    Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]

private lemma trace_conj_mul_conj_both {β : Type*} [Fintype β]
    (E E' U M₁ M₂ : Matrix β β ℂ) :
    (Eᴴ * (U * M₁ * Uᴴ) * E' * (U * M₂ * Uᴴ)).trace =
      ((Uᴴ * E * U)ᴴ * M₁ * (Uᴴ * E' * U) * M₂).trace := by
  rw [show Eᴴ * (U * M₁ * Uᴴ) * E' * (U * M₂ * Uᴴ) =
      (Eᴴ * U * M₁ * Uᴴ * E' * U * M₂) * Uᴴ by simp only [Matrix.mul_assoc],
    Matrix.trace_mul_comm]; simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]

private def legsSiteEquiv {σ : Type*} [DecidableEq σ] (J : Finset σ) :
    (J ⊕ {s : σ // s ∉ J}) ≃ σ where
  toFun := Sum.elim (fun s ↦ s.1) (fun s ↦ s.1)
  invFun s := if hs : s ∈ J then Sum.inl ⟨s, hs⟩ else Sum.inr ⟨s, hs⟩
  left_inv s := by rcases s with ⟨_, hx⟩ | ⟨_, hx⟩ <;> simp [hx]
  right_inv s := by by_cases hs : s ∈ J <;> simp [hs]

private lemma conjCoeff_piKronecker_legsInsert {σ α ι : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype α] [DecidableEq α] (op : ι → Matrix α α ℂ) (U : σ → Matrix.unitaryGroup α ℂ)
    (J : Finset σ) (g e : J → ι) (h f : {s : σ // s ∉ J} → ι) :
    conjCoeff (multiOp op) (Matrix.piKronecker fun s ↦ (U s : Matrix α α ℂ))
        (legsInsert J g h) (legsInsert J e f) =
      conjCoeff (multiOp op) (Matrix.piKronecker fun s : J ↦ (U s.1 : Matrix α α ℂ)) g e *
        conjCoeff (multiOp op)
          (Matrix.piKronecker fun s : {s : σ // s ∉ J} ↦ (U s.1 : Matrix α α ℂ)) h f := by
  rw [conjCoeff_piKronecker, conjCoeff_piKronecker, conjCoeff_piKronecker,
    ← Fintype.prod_equiv (legsSiteEquiv J) _
      (fun s ↦ conjCoeff op (U s : Matrix α α ℂ) (legsInsert J g h s) (legsInsert J e f s))
      fun _ ↦ rfl,
    Fintype.prod_sum_type]
  exact congrArg₂ (· * ·)
    (Finset.prod_congr rfl fun s _ ↦ by simp [legsSiteEquiv])
    (Finset.prod_congr rfl fun s _ ↦ by simp [legsSiteEquiv, legsInsert_of_notMem s.2])

private lemma localUnitary_conj_multiOp_legsInsert {σ α ι : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype α] [DecidableEq α] [Fintype ι] {op : ι → Matrix α α ℂ} {idIdx : ι}
    (hB : IsUnitaryBasis op idIdx) (U : σ → Matrix.unitaryGroup α ℂ) (J : Finset σ)
    (e : J → ι) (f : {s : σ // s ∉ J} → ι) :
    let Umat : Matrix (σ → α) (σ → α) ℂ := Matrix.piKronecker fun s ↦ (U s : Matrix α α ℂ)
    let UJ : Matrix (J → α) (J → α) ℂ := Matrix.piKronecker fun s : J ↦ (U s.1 : Matrix α α ℂ)
    let Uhat : Matrix ({s : σ // s ∉ J} → α) ({s : σ // s ∉ J} → α) ℂ :=
      Matrix.piKronecker fun s : {s : σ // s ∉ J} ↦ (U s.1 : Matrix α α ℂ)
    Umatᴴ * multiOp op (legsInsert J e f) * Umat =
      ∑ g : J → ι, ∑ h : {s : σ // s ∉ J} → ι,
        (conjCoeff (multiOp op) UJ g e * conjCoeff (multiOp op) Uhat h f) •
          multiOp op (legsInsert J g h) := by
  classical
  intro Umat UJ Uhat
  rw [unitary_conj_eq_sum_conjCoeff (isUnitaryBasis_multiOp hB) Umat (legsInsert J e f),
    ← (legsInsertEquiv J).sum_comp, Fintype.sum_prod_type]
  dsimp only [Umat, UJ, Uhat]; simp_rw [legsInsertEquiv_apply, conjCoeff_piKronecker_legsInsert]

private lemma tensorEnum_localUnitary_aux {σ α ι R : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι] [CommSemiring R] [Algebra ℂ R]
    {op : ι → Matrix α α ℂ} (idIdx : ι) (hB : IsUnitaryBasis op idIdx)
    (U : σ → Matrix.unitaryGroup α ℂ) (J : Finset σ) (w : ℕ → R)
    (Φ : Matrix (σ → α) (σ → α) ℂ →ₗ[ℂ] Matrix (σ → α) (σ → α) ℂ →ₗ[ℂ] ℂ)
    (e e' : J → ι) :
    let Umat : Matrix (σ → α) (σ → α) ℂ := Matrix.piKronecker fun s ↦ (U s : Matrix α α ℂ)
    let UJ : Matrix (J → α) (J → α) ℂ := Matrix.piKronecker fun s : J ↦ (U s.1 : Matrix α α ℂ)
    ∑ f : {s : σ // s ∉ J} → ι,
      Φ (Umatᴴ * multiOp op (legsInsert J e f) * Umat)ᴴ
        (Umatᴴ * multiOp op (legsInsert J e' f) * Umat) • w (opWeight idIdx f) =
      ∑ g : J → ι, ∑ g' : J → ι,
        (star (conjCoeff (multiOp op) UJ g e) * conjCoeff (multiOp op) UJ g' e') •
          ∑ h : {s : σ // s ∉ J} → ι,
            Φ (multiOp op (legsInsert J g h))ᴴ (multiOp op (legsInsert J g' h)) •
              w (opWeight idIdx h) := by
  intro Umat UJ
  let Uhat : Matrix ({s : σ // s ∉ J} → α) ({s : σ // s ∉ J} → α) ℂ :=
    Matrix.piKronecker fun s : {s : σ // s ∉ J} ↦ (U s.1 : Matrix α α ℂ)
  have htr (f : {s : σ // s ∉ J} → ι) :
      Φ (Umatᴴ * multiOp op (legsInsert J e f) * Umat)ᴴ
        (Umatᴴ * multiOp op (legsInsert J e' f) * Umat) =
        ∑ g : J → ι, ∑ g' : J → ι,
          ∑ h : {s : σ // s ∉ J} → ι, ∑ h' : {s : σ // s ∉ J} → ι,
          (star (conjCoeff (multiOp op) UJ g e) * conjCoeff (multiOp op) UJ g' e') *
            (star (conjCoeff (multiOp op) Uhat h f) * conjCoeff (multiOp op) Uhat h' f) *
            Φ (multiOp op (legsInsert J g h))ᴴ (multiOp op (legsInsert J g' h')) := by
    rw [congrArg Matrix.conjTranspose (localUnitary_conj_multiOp_legsInsert hB U J e f),
      localUnitary_conj_multiOp_legsInsert hB U J e' f]
    simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, star_mul', map_sum,
      LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [sum_four_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [htr, Finset.sum_smul]; rw [sum_five_swap]
  refine Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun g' _ ↦ ?_
  set c : ℂ := star (conjCoeff (multiOp op) UJ g e) * conjCoeff (multiOp op) UJ g' e'
  have hinner (h h' : {s : σ // s ∉ J} → ι) :
      (∑ f : {s : σ // s ∉ J} → ι, (c * (star (conjCoeff (multiOp op) Uhat h f) *
          conjCoeff (multiOp op) Uhat h' f) *
        Φ (multiOp op (legsInsert J g h))ᴴ (multiOp op (legsInsert J g' h'))) •
        w (opWeight idIdx f)) =
      if h = h' then c • (Φ (multiOp op (legsInsert J g h))ᴴ (multiOp op (legsInsert J g' h)) •
        w (opWeight idIdx h)) else 0 := by
    simp_rw [show ∀ f, (c * (star (conjCoeff (multiOp op) Uhat h f) *
          conjCoeff (multiOp op) Uhat h' f) *
        Φ (multiOp op (legsInsert J g h))ᴴ (multiOp op (legsInsert J g' h'))) •
        w (opWeight idIdx f) =
      (c * Φ (multiOp op (legsInsert J g h))ᴴ (multiOp op (legsInsert J g' h'))) •
        ((star (conjCoeff (multiOp op) Uhat h f) * conjCoeff (multiOp op) Uhat h' f) •
          w (opWeight idIdx f)) from fun f ↦ by rw [smul_smul]; congr 1; ring,
      ← Finset.smul_sum]; dsimp only [Uhat]
    rw [sum_star_conjCoeff_piKronecker_smul_weight idIdx hB (fun s ↦ U s.1) w h h']
    split_ifs with hh'; · subst hh'; rw [smul_smul]
    · simp
  simp_rw [hinner]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.smul_sum]

private lemma mvp_C_mul_mul (a : ℂ) (x y : MvPolynomial (Fin 2) ℂ) :
    MvPolynomial.C a * x * y = a • (x * y) := by
  rw [mul_assoc, MvPolynomial.smul_eq_C_mul]

variable {σ α ι : Type*} [Fintype σ] [DecidableEq σ] [Fintype α] [DecidableEq α]
  [Fintype ι] [DecidableEq ι]

/-- **Theorem 5.1** (`\label{theorem:tensor-A-unitary-covariance}`): local-unitary covariance of
`tensorEnumA`. -/
theorem tensorEnumA_localUnitary_conj {op : ι → Matrix α α ℂ} {idIdx : ι}
    (hB : IsUnitaryBasis op idIdx) (J : Finset σ) (U : σ → Matrix.unitaryGroup α ℂ)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) :
    let Umat : Matrix (σ → α) (σ → α) ℂ := Matrix.piKronecker fun s ↦ (U s : Matrix α α ℂ)
    let UJ : Matrix (J → α) (J → α) ℂ := Matrix.piKronecker fun s : J ↦ (U s.1 : Matrix α α ℂ)
    tensorEnumA op idIdx J (Umat * M₁ * Umatᴴ) (Umat * M₂ * Umatᴴ) =
      tensorUnitaryRep op UJ (tensorEnumA op idIdx J M₁ M₂) := by
  intro _ _; refine Matrix.ext fun e e' ↦ ?_
  have h := tensorEnum_localUnitary_aux idIdx hB U J (fun d ↦ (Polynomial.X : Polynomial ℂ) ^ d)
    (kernelA M₁ M₂) e e'; dsimp only at h
  simp only [kernelA_apply, ← trace_conj_mul_conj_left, ← trace_conj_mul_conj_right] at h
  simpa only [tensorEnumA_apply, tensorUnitaryRep_apply, ← Polynomial.smul_eq_C_mul] using h

/-- Homogeneous version of **Theorem 5.1**: local-unitary covariance of `homTensorEnumA`. -/
theorem homTensorEnumA_localUnitary_conj {op : ι → Matrix α α ℂ} {idIdx : ι}
    (hB : IsUnitaryBasis op idIdx) (J : Finset σ) (U : σ → Matrix.unitaryGroup α ℂ)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) :
    let Umat : Matrix (σ → α) (σ → α) ℂ := Matrix.piKronecker fun s ↦ (U s : Matrix α α ℂ)
    let UJ : Matrix (J → α) (J → α) ℂ := Matrix.piKronecker fun s : J ↦ (U s.1 : Matrix α α ℂ)
    homTensorEnumA op idIdx J (Umat * M₁ * Umatᴴ) (Umat * M₂ * Umatᴴ) =
      tensorUnitaryRep op UJ (homTensorEnumA op idIdx J M₁ M₂) := by
  intro _ _; refine Matrix.ext fun e e' ↦ ?_
  have h := tensorEnum_localUnitary_aux idIdx hB U J
    (fun d ↦ (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) ^
      (Fintype.card {s : σ // s ∉ J} - d) * MvPolynomial.X 1 ^ d) (kernelA M₁ M₂) e e'
  dsimp only at h
  simp only [kernelA_apply, ← trace_conj_mul_conj_left, ← trace_conj_mul_conj_right] at h
  simpa only [homTensorEnumA_apply, tensorUnitaryRep_apply, mvp_C_mul_mul] using h

/-- **Corollary 5.1** (repaired covariance): local-unitary covariance of `tensorEnumB`. -/
theorem tensorEnumB_localUnitary_conj {op : ι → Matrix α α ℂ} {idIdx : ι}
    (hB : IsUnitaryBasis op idIdx) (J : Finset σ) (U : σ → Matrix.unitaryGroup α ℂ)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) :
    let Umat : Matrix (σ → α) (σ → α) ℂ := Matrix.piKronecker fun s ↦ (U s : Matrix α α ℂ)
    let UJ : Matrix (J → α) (J → α) ℂ := Matrix.piKronecker fun s : J ↦ (U s.1 : Matrix α α ℂ)
    tensorEnumB op idIdx J (Umat * M₁ * Umatᴴ) (Umat * M₂ * Umatᴴ) =
      tensorUnitaryRep op UJ (tensorEnumB op idIdx J M₁ M₂) := by
  intro _ _; refine Matrix.ext fun e e' ↦ ?_
  have h := tensorEnum_localUnitary_aux idIdx hB U J (fun d ↦ (Polynomial.X : Polynomial ℂ) ^ d)
    (kernelB M₁ M₂) e e'; dsimp only at h
  simp only [kernelB_apply, ← trace_conj_mul_conj_both] at h
  simpa only [tensorEnumB_apply, tensorUnitaryRep_apply, ← Polynomial.smul_eq_C_mul] using h

/-- Homogeneous version of **Corollary 5.1** (repaired): LU covariance of `homTensorEnumB`. -/
theorem homTensorEnumB_localUnitary_conj {op : ι → Matrix α α ℂ} {idIdx : ι}
    (hB : IsUnitaryBasis op idIdx) (J : Finset σ) (U : σ → Matrix.unitaryGroup α ℂ)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) :
    let Umat : Matrix (σ → α) (σ → α) ℂ := Matrix.piKronecker fun s ↦ (U s : Matrix α α ℂ)
    let UJ : Matrix (J → α) (J → α) ℂ := Matrix.piKronecker fun s : J ↦ (U s.1 : Matrix α α ℂ)
    homTensorEnumB op idIdx J (Umat * M₁ * Umatᴴ) (Umat * M₂ * Umatᴴ) =
      tensorUnitaryRep op UJ (homTensorEnumB op idIdx J M₁ M₂) := by
  intro _ _; refine Matrix.ext fun e e' ↦ ?_
  have h := tensorEnum_localUnitary_aux idIdx hB U J
    (fun d ↦ (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) ^
      (Fintype.card {s : σ // s ∉ J} - d) * MvPolynomial.X 1 ^ d) (kernelB M₁ M₂) e e'
  dsimp only at h
  simp only [kernelB_apply, ← trace_conj_mul_conj_both] at h
  simpa only [homTensorEnumB_apply, tensorUnitaryRep_apply, mvp_C_mul_mul] using h

omit [Fintype σ] [Fintype ι] [DecidableEq ι] in
private lemma conjCoeff_piKronecker_singleton (op : ι → Matrix α α ℂ)
    (U : σ → Matrix.unitaryGroup α ℂ) (j : σ) (e g : ι) :
    conjCoeff (multiOp op)
        (Matrix.piKronecker fun s : ({j} : Finset σ) ↦ (U s.1 : Matrix α α ℂ))
        (singletonLegEquiv j ι e) (singletonLegEquiv j ι g) = conjCoeff op (U j) e g := by
  rw [conjCoeff_piKronecker]
  rw [Finset.prod_eq_single (⟨j, Finset.mem_singleton_self j⟩ : ↥({j} : Finset σ))]
  · simp
  · intro ⟨x, hx⟩ _ hne; rw [Finset.mem_singleton] at hx; subst hx; exact absurd rfl hne
  · intro hj; exact absurd (Finset.mem_univ _) hj

omit [Fintype σ] [DecidableEq ι] in
private lemma tensorUnitaryRep_singleton_apply {R : Type*} [CommSemiring R] [Algebra ℂ R]
    (op : ι → Matrix α α ℂ) (U : σ → Matrix.unitaryGroup α ℂ) (j : σ)
    (T : Matrix (↥({j} : Finset σ) → ι) (↥({j} : Finset σ) → ι) R) (T' : Matrix ι ι R)
    (hTT' : ∀ e e' : ι, T (singletonLegEquiv j ι e) (singletonLegEquiv j ι e') = T' e e')
    (e e' : ι) :
    tensorUnitaryRep op
        (Matrix.piKronecker fun s : ({j} : Finset σ) ↦ (U s.1 : Matrix α α ℂ)) T
        (singletonLegEquiv j ι e) (singletonLegEquiv j ι e') =
      unitaryRep op (U j) T' e e' := by
  rw [tensorUnitaryRep_apply, unitaryRep_apply, ← (singletonLegEquiv j ι).sum_comp]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [← (singletonLegEquiv j ι).sum_comp]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [conjCoeff_piKronecker_singleton, conjCoeff_piKronecker_singleton, hTT']

omit [Fintype σ] [DecidableEq ι] in
private lemma vectorEnum_localUnitary_of_singleton {R : Type*} [CommSemiring R] [Algebra ℂ R]
    (op : ι → Matrix α α ℂ) (U : σ → Matrix.unitaryGroup α ℂ) (j : σ)
    (T_U T : Matrix ι ι R) (S_U S : Matrix (↥({j} : Finset σ) → ι) (↥({j} : Finset σ) → ι) R)
    (hU : ∀ e e' : ι, S_U (singletonLegEquiv j ι e) (singletonLegEquiv j ι e') = T_U e e')
    (h0 : ∀ e e' : ι, S (singletonLegEquiv j ι e) (singletonLegEquiv j ι e') = T e e')
    (hcov : S_U = tensorUnitaryRep op
      (Matrix.piKronecker fun s : ({j} : Finset σ) ↦ (U s.1 : Matrix α α ℂ)) S) :
    T_U = unitaryRep op (U j) T := by
  refine Matrix.ext fun e e' ↦ ?_
  rw [← hU e e', hcov]; exact tensorUnitaryRep_singleton_apply op U j S T h0 e e'

/-- **Theorem 4.1** (`\label{theorem:vector-LU-covariant}`): LU covariance of `vectorEnumA`. -/
theorem vectorEnumA_localUnitary_conj {op : ι → Matrix α α ℂ} {idIdx : ι}
    (hB : IsUnitaryBasis op idIdx) (j : σ) (U : σ → Matrix.unitaryGroup α ℂ)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) :
    let Umat : Matrix (σ → α) (σ → α) ℂ := Matrix.piKronecker fun s ↦ (U s : Matrix α α ℂ)
    vectorEnumA op idIdx j (Umat * M₁ * Umatᴴ) (Umat * M₂ * Umatᴴ) =
      unitaryRep op (U j) (vectorEnumA op idIdx j M₁ M₂) :=
  vectorEnum_localUnitary_of_singleton op U j _ _ _ _
    (tensorEnumA_singleton_apply op idIdx j _ _) (tensorEnumA_singleton_apply op idIdx j M₁ M₂)
    (tensorEnumA_localUnitary_conj hB {j} U M₁ M₂)

/-- Homogeneous version of **Theorem 4.1**: LU covariance of `homVectorEnumA`. -/
theorem homVectorEnumA_localUnitary_conj {op : ι → Matrix α α ℂ} {idIdx : ι}
    (hB : IsUnitaryBasis op idIdx) (j : σ) (U : σ → Matrix.unitaryGroup α ℂ)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) :
    let Umat : Matrix (σ → α) (σ → α) ℂ := Matrix.piKronecker fun s ↦ (U s : Matrix α α ℂ)
    homVectorEnumA op idIdx j (Umat * M₁ * Umatᴴ) (Umat * M₂ * Umatᴴ) =
      unitaryRep op (U j) (homVectorEnumA op idIdx j M₁ M₂) :=
  vectorEnum_localUnitary_of_singleton op U j _ _ _ _
    (homTensorEnumA_singleton_apply op idIdx j _ _)
    (homTensorEnumA_singleton_apply op idIdx j M₁ M₂)
    (homTensorEnumA_localUnitary_conj hB {j} U M₁ M₂)

/-- **Theorem 4.4** (repaired covariance): LU covariance of `vectorEnumB`. -/
theorem vectorEnumB_localUnitary_conj {op : ι → Matrix α α ℂ} {idIdx : ι}
    (hB : IsUnitaryBasis op idIdx) (j : σ) (U : σ → Matrix.unitaryGroup α ℂ)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) :
    let Umat : Matrix (σ → α) (σ → α) ℂ := Matrix.piKronecker fun s ↦ (U s : Matrix α α ℂ)
    vectorEnumB op idIdx j (Umat * M₁ * Umatᴴ) (Umat * M₂ * Umatᴴ) =
      unitaryRep op (U j) (vectorEnumB op idIdx j M₁ M₂) :=
  vectorEnum_localUnitary_of_singleton op U j _ _ _ _
    (tensorEnumB_singleton_apply op idIdx j _ _) (tensorEnumB_singleton_apply op idIdx j M₁ M₂)
    (tensorEnumB_localUnitary_conj hB {j} U M₁ M₂)

/-- Homogeneous version of **Theorem 4.4** (repaired): LU covariance of `homVectorEnumB`. -/
theorem homVectorEnumB_localUnitary_conj {op : ι → Matrix α α ℂ} {idIdx : ι}
    (hB : IsUnitaryBasis op idIdx) (j : σ) (U : σ → Matrix.unitaryGroup α ℂ)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) :
    let Umat : Matrix (σ → α) (σ → α) ℂ := Matrix.piKronecker fun s ↦ (U s : Matrix α α ℂ)
    homVectorEnumB op idIdx j (Umat * M₁ * Umatᴴ) (Umat * M₂ * Umatᴴ) =
      unitaryRep op (U j) (homVectorEnumB op idIdx j M₁ M₂) :=
  vectorEnum_localUnitary_of_singleton op U j _ _ _ _
    (homTensorEnumB_singleton_apply op idIdx j _ _)
    (homTensorEnumB_singleton_apply op idIdx j M₁ M₂)
    (homTensorEnumB_localUnitary_conj hB {j} U M₁ M₂)

end TensorAndVectorCovariance

section WeightedTraceEquivariance

private lemma conjCoeff_piKronecker_spliceKJ {σ α ι : Type*} [DecidableEq σ] [Fintype α]
    [DecidableEq α] (op : ι → Matrix α α ℂ) (U : σ → Matrix.unitaryGroup α ℂ)
    {K J : Finset σ} (hKJ : K ⊆ J) (f g : K → ι) (e h : {s : J // s.1 ∉ K} → ι) :
    conjCoeff (multiOp op) (Matrix.piKronecker fun s : J ↦ (U s.1 : Matrix α α ℂ))
        (spliceKJ hKJ f e) (spliceKJ hKJ g h) =
      conjCoeff (multiOp op) (Matrix.piKronecker fun s : K ↦ (U s.1 : Matrix α α ℂ)) f g *
        conjCoeff (multiOp op)
          (Matrix.piKronecker fun s : {s : J // s.1 ∉ K} ↦ (U s.1.1 : Matrix α α ℂ))
          e h := by
  let eKJ : (K ⊕ {s : J // s.1 ∉ K}) ≃ J :=
    { toFun := Sum.elim (fun k ↦ ⟨k.1, hKJ k.2⟩) (fun s ↦ s.1)
      invFun := fun s ↦ if hs : s.1 ∈ K then Sum.inl ⟨s.1, hs⟩ else Sum.inr ⟨s, hs⟩
      left_inv := fun s ↦ by cases s with | inl k => simp [k.2] | inr x => simp [x.2]
      right_inv := fun s ↦ by by_cases hs : s.1 ∈ K <;> simp [hs] }
  rw [conjCoeff_piKronecker, conjCoeff_piKronecker, conjCoeff_piKronecker,
    ← Fintype.prod_equiv eKJ _
      (fun s : J ↦ conjCoeff op (U s.1 : Matrix α α ℂ) (spliceKJ hKJ f e s) (spliceKJ hKJ g h s))
      fun _ ↦ rfl,
    Fintype.prod_sum_type]
  exact congrArg₂ (· * ·)
    (Finset.prod_congr rfl fun k _ ↦ by simp [eKJ, k.2])
    (Finset.prod_congr rfl fun s _ ↦ by simp [eKJ, s.2])

/-- **Proposition 5.2**: weighted trace `tensorWeightedTrace idIdx hKJ` intertwines
`tensorUnitaryRep op UJ` and `tensorUnitaryRep op UK`. -/
theorem tensorUnitaryRep_comp_tensorWeightedTrace {σ α ι : Type*} [DecidableEq σ]
    [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    {op : ι → Matrix α α ℂ} {idIdx : ι} (hB : IsUnitaryBasis op idIdx)
    (U : σ → Matrix.unitaryGroup α ℂ) {K J : Finset σ} (hKJ : K ⊆ J) :
    let UK : Matrix (K → α) (K → α) ℂ := Matrix.piKronecker fun s : K ↦ (U s.1 : Matrix α α ℂ)
    let UJ : Matrix (J → α) (J → α) ℂ := Matrix.piKronecker fun s : J ↦ (U s.1 : Matrix α α ℂ)
    (tensorUnitaryRep (R := Polynomial ℂ) op UK).comp (tensorWeightedTrace idIdx hKJ) =
      (tensorWeightedTrace idIdx hKJ).comp (tensorUnitaryRep (R := Polynomial ℂ) op UJ) := by
  intro UK UJ
  let UJKnot : Matrix ({s : J // s.1 ∉ K} → α) ({s : J // s.1 ∉ K} → α) ℂ :=
    Matrix.piKronecker fun s : {s : J // s.1 ∉ K} ↦ (U s.1.1 : Matrix α α ℂ)
  refine LinearMap.ext fun T ↦ Matrix.ext fun g g' ↦ ?_
  symm; rw [LinearMap.comp_apply, tensorWeightedTrace_apply]
  have hre (h : {s : J // s.1 ∉ K} → ι) :
      tensorUnitaryRep (R := Polynomial ℂ) op UJ T (spliceKJ hKJ g h) (spliceKJ hKJ g' h) =
        ∑ f : K → ι, ∑ f' : K → ι,
          ∑ e : {s : J // s.1 ∉ K} → ι, ∑ e' : {s : J // s.1 ∉ K} → ι,
          (star (conjCoeff (multiOp op) UK f g) * conjCoeff (multiOp op) UK f' g') •
            ((star (conjCoeff (multiOp op) UJKnot e h) * conjCoeff (multiOp op) UJKnot e' h) •
              T (spliceKJ hKJ f e) (spliceKJ hKJ f' e')) := by
    rw [tensorUnitaryRep_apply, ← (spliceKJEquiv hKJ).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    simp_rw [← (spliceKJEquiv hKJ).sum_comp, Fintype.sum_prod_type]; rw [Finset.sum_comm]
    dsimp only [UJ, UK, UJKnot]
    simp_rw [spliceKJEquiv_apply, conjCoeff_piKronecker_spliceKJ, star_mul']
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by rw [smul_smul]; congr 1; ring
  simp_rw [hre, Finset.mul_sum]; rw [sum_five_swap, LinearMap.comp_apply, tensorUnitaryRep_apply]
  refine Finset.sum_congr rfl fun f _ ↦ Finset.sum_congr rfl fun f' _ ↦ ?_
  rw [tensorWeightedTrace_apply, Finset.smul_sum]
  set c : ℂ := star (conjCoeff (multiOp op) UK f g) * conjCoeff (multiOp op) UK f' g'
  have hinner (e e' : {s : J // s.1 ∉ K} → ι) :
      (∑ h : {s : J // s.1 ∉ K} → ι, Polynomial.X ^ opWeight idIdx h *
        (c • ((star (conjCoeff (multiOp op) UJKnot e h) * conjCoeff (multiOp op) UJKnot e' h) •
          T (spliceKJ hKJ f e) (spliceKJ hKJ f' e')))) =
      if e = e' then
        c • (Polynomial.X ^ opWeight idIdx e * T (spliceKJ hKJ f e) (spliceKJ hKJ f' e))
      else 0 := by
    simp_rw [show ∀ h, Polynomial.X ^ opWeight idIdx h *
        (c • ((star (conjCoeff (multiOp op) UJKnot e h) * conjCoeff (multiOp op) UJKnot e' h) •
          T (spliceKJ hKJ f e) (spliceKJ hKJ f' e'))) =
        (c • T (spliceKJ hKJ f e) (spliceKJ hKJ f' e')) *
          ((star (conjCoeff (multiOp op) UJKnot e h) * conjCoeff (multiOp op) UJKnot e' h) •
            Polynomial.X ^ opWeight idIdx h) from fun _ ↦ by
      simp only [Polynomial.smul_eq_C_mul]; ring, ← Finset.mul_sum]; dsimp only [UJKnot]
    rw [sum_conjCoeff_piKronecker_mul_X_pow idIdx hB
      (fun s : {s : J // s.1 ∉ K} ↦ U s.1.1) e e']
    split_ifs with hee'; · subst hee'; simp only [Polynomial.smul_eq_C_mul]; ring
    · simp
  simp_rw [hinner]; simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

end WeightedTraceEquivariance

section WignerCovariance
variable {α ι R : Type*} [Fintype α] [DecidableEq α] [Fintype ι] [CommSemiring R] [Algebra ℂ R]

/-- **Lemma 4.3** (`\label{lemma:Wigner-transform-covariance}`, repaired commutation):
`wignerTransform` commutes with `unitaryRep op U`, i.e., `Ψ ∘ Λ(U) = Λ(U) ∘ Ψ`. -/
theorem wignerTransform_comp_unitaryRep {op : ι → Matrix α α ℂ} {idIdx : ι}
    (hB : IsUnitaryBasis op idIdx) (U : Matrix α α ℂ) :
    (wignerTransform (R := R) op).comp (unitaryRep op U) =
      (unitaryRep op U).comp (wignerTransform op) := by
  refine LinearMap.ext fun T ↦ Matrix.ext fun f f' ↦ ?_
  simp only [LinearMap.comp_apply, wignerTransform_apply, unitaryRep_apply, Finset.smul_sum,
    smul_smul]
  rw [sum_four_comm]; conv_rhs => rw [sum_four_comm]
  refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun e' _ ↦ ?_
  have hs1 : (∑ g : ι, ∑ g' : ι,
      ((Fintype.card α : ℂ) ^ 2)⁻¹ * ((op f)ᴴ * op g * op f' * (op g')ᴴ).trace *
        (star (conjCoeff op U e g) * conjCoeff op U e' g')) =
      ((Fintype.card α : ℂ) ^ 2)⁻¹ *
        ((op f)ᴴ * (U * op e * Uᴴ) * op f' * (U * (op e')ᴴ * Uᴴ)).trace := by
    rw [unitary_mul_conj_eq_sum_star_conjCoeff hB U e,
      unitary_mul_conjTranspose_conj_eq_sum hB U e']
    simp only [Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_sum,
      Matrix.trace_smul, smul_eq_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hs2 : (∑ g : ι, ∑ g' : ι,
      star (conjCoeff op U g f) * conjCoeff op U g' f' *
        (((Fintype.card α : ℂ) ^ 2)⁻¹ * ((op g)ᴴ * op e * op g' * (op e')ᴴ).trace)) =
      ((Fintype.card α : ℂ) ^ 2)⁻¹ *
        ((Uᴴ * (op f)ᴴ * U) * op e * (Uᴴ * op f' * U) * (op e')ᴴ).trace := by
    rw [unitary_conj_conjTranspose_eq_sum hB U f, unitary_conj_eq_sum_conjCoeff hB U f']
    simp only [Matrix.sum_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_sum,
      Matrix.trace_smul, smul_eq_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hcyc : ((op f)ᴴ * (U * op e * Uᴴ) * op f' * (U * (op e')ᴴ * Uᴴ)).trace =
      ((Uᴴ * (op f)ᴴ * U) * op e * (Uᴴ * op f' * U) * (op e')ᴴ).trace := by
    rw [show (op f)ᴴ * (U * op e * Uᴴ) * op f' * (U * (op e')ᴴ * Uᴴ) =
        ((op f)ᴴ * U * op e * Uᴴ * op f' * U * (op e')ᴴ) * Uᴴ by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
  simp only [← Finset.sum_smul]; rw [hs1, hs2, hcyc]

/-- Multi-leg version of **Lemma 4.3**: `tensorWignerTransform` commutes with
`tensorUnitaryRep`. -/
theorem tensorWignerTransform_comp_tensorUnitaryRep {κ : Type*} [Fintype κ] [DecidableEq κ]
    {op : ι → Matrix α α ℂ} {idIdx : ι} (hB : IsUnitaryBasis op idIdx)
    (Umat : Matrix (κ → α) (κ → α) ℂ) :
    (tensorWignerTransform (R := R) (κ := κ) op).comp (tensorUnitaryRep op Umat) =
      (tensorUnitaryRep op Umat).comp (tensorWignerTransform op) := by
  rw [tensorWignerTransform_def, tensorUnitaryRep_def]
  exact wignerTransform_comp_unitaryRep (isUnitaryBasis_multiOp hB) Umat

end WignerCovariance

end LocalUnitaryCovariance

end Papers.arxiv_2211_02756
