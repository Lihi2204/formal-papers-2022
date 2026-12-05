module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harm Derksen, Visu Makam, Jeroen Zuiddam,
   "Subrank and optimal reduction of scalar multiplications to generic tensors",
   arXiv:2205.15168, https://arxiv.org/abs/2205.15168, DOI: https://doi.org/10.1112/jlms.12963.
   Original paper copyright (c) 2022–2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_15168.SubspaceDecompDefs

/-!
# Differential of the Subrank Parametrization Map

Tangent-space and differential analysis of $\psi_r$ from Section 3.1 of Harm Derksen, Visu Makam,
and Jeroen Zuiddam, *Subrank and optimal reduction of scalar multiplications to generic tensors*
(`main-arxiv.tex`, `arXiv:2205.15168`), under standard Lean axioms.

## Source correspondence

`main-arxiv.tex` (`arXiv:2205.15168`):
- Section 3.1, lines 658–667 ($Y_r$ and $d\psi_r$): `subrankTangentSubmodule`, `diffPsi`,
  `diffPsi3`, `range_diffPsi_eq_top_iff_mulVec_surjective_jacobiMatrixAt`.
- Section 3.1, Lemma 3.2 (lines 670–682): `le_genericSubrank_of_isOpen_range_diffPsi_eq_top`,
  `le_genericSubrank_iff_exists_isOpen_range_diffPsi_eq_top`,
  `le_genericSubrank_of_isOpen_range_diffPsi3_eq_top`,
  `le_genericSubrank_iff_exists_isOpen_range_diffPsi3_eq_top`.
- Section 3.1, Lemma 3.3 (lines 688–701): `diffPsi_eq_glPiAction_diffPsi_one`,
  `range_diffPsi_eq_map_glPiAction`, `range_diffPsi3_eq_map_glPiAction`.
- Section 3.1, Corollary 3.4 (`\label{cor:im-d-subrank}`, lines 704–707):
  `le_genericSubrank_of_isOpen_range_diffPsi_one_eq_top`,
  `le_genericSubrank_iff_exists_isOpen_range_diffPsi_one_eq_top`,
  `le_genericSubrank_of_isOpen_range_diffPsi3_one_eq_top`,
  `le_genericSubrank_iff_exists_isOpen_range_diffPsi3_one_eq_top`.
- Section 3.1, Lemmas 3.5–3.6, Corollary 3.7 (lines 721–760):
  `image_diffPsi3_one_subrankTangentSubmodule`, `sliceMat1`/`2`/`3`, `sliceSpan1`/`2`/`3`,
  `range_diffPsi3_one_slot1`/`2`/`3`, `range_diffPsi_one_eq_sup`, `range_diffPsi3_one_eq_sup`.

-/

public section

open scoped Matrix TensorProduct

namespace Papers.arxiv_2205_15168

open PiTensorProduct AlgebraicGeometry

/-! ### Tangent space $Y_r$ and differential $(d\psi_r)_{(g, T)}$ -/

/-- Tangent submodule $Y_r$ of the subrank support space $X_r$, consisting of tensors whose
off-diagonal entries inside the top-left $r \times \dots \times r$ block vanish. -/
def subrankTangentSubmodule (K : Type*) [CommSemiring K] {ι : Type*} (n : ι → ℕ) (r : ℕ)
    (hr : ∀ i, r ≤ n i) : Submodule K ((∀ i, Fin (n i)) → K) where
  carrier := {T | ∀ x : ι → Fin r, ¬(∀ i j, x i = x j) →
    T (fun i ↦ Fin.castLE (hr i) (x i)) = 0}
  add_mem' {_ _} h₁ h₂ x hx := by simp [h₁ x hx, h₂ x hx]
  zero_mem' _ _ := rfl
  smul_mem' _ {_} hT x hx := by simp [hT x hx]

theorem subrankTangentSubmodule_def (K : Type*) [CommSemiring K] {ι : Type*} (n : ι → ℕ) (r : ℕ)
    (hr : ∀ i, r ≤ n i) : (subrankTangentSubmodule K n r hr : Set ((∀ i, Fin (n i)) → K)) =
      {T | ∀ x : ι → Fin r, ¬(∀ i j, x i = x j) →
        T (fun i ↦ Fin.castLE (hr i) (x i)) = 0} := by rfl

@[simp, grind =] theorem mem_subrankTangentSubmodule_iff {K ι : Type*} [CommSemiring K]
    {n : ι → ℕ} {r : ℕ} {hr : ∀ i, r ≤ n i} {T : (∀ i, Fin (n i)) → K} :
    T ∈ subrankTangentSubmodule K n r hr ↔
      ∀ x : ι → Fin r, ¬(∀ i j, x i = x j) → T (fun i ↦ Fin.castLE (hr i) (x i)) = 0 := by rfl

theorem mem_subrankSupportSpace_iff_mem_subrankTangentSubmodule {K ι : Type*} [Field K]
    {n : ι → ℕ} {r : ℕ} {hr : ∀ i, r ≤ n i} {T : (∀ i, Fin (n i)) → K} :
    T ∈ subrankSupportSpace K n r hr ↔ T ∈ subrankTangentSubmodule K n r hr ∧
      ∀ a : Fin r, T (fun i ↦ Fin.castLE (hr i) a) ≠ 0 := by
  rw [mem_subrankSupportSpace_iff, mem_subrankTangentSubmodule_iff]

/-- Dependent 3-family constructor `(x₀, x₁, x₂) : ∀ i : Fin 3, α i`. -/
def vec3Fam {α : Fin 3 → Type*} (x₀ : α 0) (x₁ : α 1) (x₂ : α 2) : ∀ i : Fin 3, α i :=
  Fin.cases x₀ (Fin.cases x₁ (Fin.cases x₂ finZeroElim))

@[simp, grind =] theorem vec3Fam_zero {α : Fin 3 → Type*} (x₀ : α 0) (x₁ : α 1) (x₂ : α 2) :
    vec3Fam x₀ x₁ x₂ 0 = x₀ := by rfl
@[simp, grind =] theorem vec3Fam_one {α : Fin 3 → Type*} (x₀ : α 0) (x₁ : α 1) (x₂ : α 2) :
    vec3Fam x₀ x₁ x₂ 1 = x₁ := by rfl
@[simp, grind =] theorem vec3Fam_two {α : Fin 3 → Type*} (x₀ : α 0) (x₁ : α 1) (x₂ : α 2) :
    vec3Fam x₀ x₁ x₂ 2 = x₂ := by rfl
@[simp] theorem vec3Fam_eta {α : Fin 3 → Type*} (f : ∀ i : Fin 3, α i) :
    vec3Fam (f 0) (f 1) (f 2) = f := by ext i; fin_cases i <;> rfl
@[simp] theorem vec3Fam_one_eq_one {α : Fin 3 → Type*} [∀ i, One (α i)] :
    vec3Fam (1 : α 0) (1 : α 1) (1 : α 2) = 1 := by ext i; fin_cases i <;> rfl

private lemma update_congr_dec {ι : Type*} {α : ι → Type*} (d₁ d₂ : DecidableEq ι)
    (f : ∀ j, α j) (i : ι) (v : α i) :
    @Function.update ι α d₁ f i v = @Function.update ι α d₂ f i v := by
  obtain rfl : d₁ = d₂ := funext fun a ↦ funext fun b ↦ Subsingleton.elim (d₁ a b) (d₂ a b); rfl

private lemma subtypeNeLift_congr {ι : Type*} {α : ι → Type*} (d₁ d₂ : DecidableEq ι)
    (i : ι) (m : ∀ j : ({i}ᶜ : Set ι), α j) (v : α i) :
    @Function.subtypeNeLift ι d₁ α i m v = @Function.subtypeNeLift ι d₂ α i m v := by
  obtain rfl : d₁ = d₂ := funext fun a ↦ funext fun b ↦ Subsingleton.elim (d₁ a b) (d₂ a b); rfl

private lemma prod_update_erase {K ι : Type*} [CommSemiring K] [Fintype ι] [DecidableEq ι]
    {m n : ι → ℕ} (M : ∀ j, Matrix (Fin (m j)) (Fin (n j)) K) (i : ι)
    (B : Matrix (Fin (m i)) (Fin (n i)) K) (x : ∀ j, Fin (m j)) (y : ∀ j, Fin (n j)) :
    (∏ j : ι, Function.update M i B j (x j) (y j)) =
      B (x i) (y i) * ∏ j ∈ Finset.univ.erase i, M j (x j) (y j) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
  exact congrArg (B (x i) (y i) * ·)
    (Finset.prod_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj])

private lemma coordMatAction_update_add {K ι : Type*} [CommSemiring K] [Fintype ι] [DecidableEq ι]
    {m n : ι → ℕ} (M : ∀ j, Matrix (Fin (m j)) (Fin (n j)) K) (i : ι)
    (B₁ B₂ : Matrix (Fin (m i)) (Fin (n i)) K) (T : (∀ j, Fin (n j)) → K) :
    coordMatAction (Function.update M i (B₁ + B₂)) T =
      coordMatAction (Function.update M i B₁) T + coordMatAction (Function.update M i B₂) T := by
  ext x; simp only [coordMatAction_apply, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [prod_update_erase, prod_update_erase, prod_update_erase, Matrix.add_apply]; ring

private lemma coordMatAction_update_smul {K ι : Type*} [CommSemiring K] [Fintype ι]
    [DecidableEq ι] {m n : ι → ℕ} (M : ∀ j, Matrix (Fin (m j)) (Fin (n j)) K) (i : ι) (c : K)
    (B : Matrix (Fin (m i)) (Fin (n i)) K) (T : (∀ j, Fin (n j)) → K) :
    coordMatAction (Function.update M i (c • B)) T =
      c • coordMatAction (Function.update M i B) T := by
  ext x; simp only [coordMatAction_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [prod_update_erase, prod_update_erase, Matrix.smul_apply, smul_eq_mul]; ring

/-- Differential $(d\psi_r)_{(g, T)}$ of the basis-change parametrization $\psi_r$ at $(g, T)$. -/
noncomputable def diffPsi (K : Type*) [Field K] {ι : Type*} [Fintype ι] (n : ι → ℕ) (r : ℕ)
    (hr : ∀ i, r ≤ n i) (g : ∀ i, GL (Fin (n i)) K) (T : (∀ i, Fin (n i)) → K) :
    ((∀ i, Matrix (Fin (n i)) (Fin (n i)) K) × subrankTangentSubmodule K n r hr) →ₗ[K]
      ((∀ i, Fin (n i)) → K) where
  toFun p :=
    (let _ : DecidableEq ι := Classical.decEq ι
      ∑ i : ι, coordMatAction
        (Function.update (fun j ↦ (g j : Matrix (Fin (n j)) (Fin (n j)) K)) i (p.1 i)) T) +
      glPiAction K g p.2.1
  map_add' _ _ := by
    let _ : DecidableEq ι := Classical.decEq ι
    simp only [Prod.fst_add, Pi.add_apply, coordMatAction_update_add, Finset.sum_add_distrib,
      Prod.snd_add, Submodule.coe_add, map_add]; abel
  map_smul' _ _ := by
    let _ : DecidableEq ι := Classical.decEq ι
    simp only [Prod.smul_fst, Pi.smul_apply, coordMatAction_update_smul, ← Finset.smul_sum,
      Prod.smul_snd, SetLike.val_smul, map_smul, RingHom.id_apply, smul_add]

theorem diffPsi_def (K : Type*) [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ι → ℕ) (r : ℕ) (hr : ∀ i, r ≤ n i) (g : ∀ i, GL (Fin (n i)) K) (T : (∀ i, Fin (n i)) → K)
    (p : (∀ i, Matrix (Fin (n i)) (Fin (n i)) K) × subrankTangentSubmodule K n r hr) :
    diffPsi K n r hr g T p = (∑ i : ι, coordMatAction
      (Function.update (fun j ↦ (g j : Matrix (Fin (n j)) (Fin (n j)) K)) i (p.1 i)) T) +
      glPiAction K g p.2.1 := by
  dsimp [diffPsi]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [update_congr_dec (Classical.decEq ι) _]

@[simp, grind =] theorem diffPsi_apply {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    {n : ι → ℕ} {r : ℕ} {hr : ∀ i, r ≤ n i} (g : ∀ i, GL (Fin (n i)) K) (T : (∀ i, Fin (n i)) → K)
    (p : (∀ i, Matrix (Fin (n i)) (Fin (n i)) K) × subrankTangentSubmodule K n r hr) :
    diffPsi K n r hr g T p = (∑ i : ι, coordMatAction
      (Function.update (fun j ↦ (g j : Matrix (Fin (n j)) (Fin (n j)) K)) i (p.1 i)) T) +
      glPiAction K g p.2.1 := diffPsi_def K n r hr g T p

private def vec3DomEquiv (K : Type*) [CommSemiring K] (n : Fin 3 → ℕ) (r : ℕ)
    (hr : ∀ i, r ≤ n i) :
    (Matrix (Fin (n 0)) (Fin (n 0)) K × Matrix (Fin (n 1)) (Fin (n 1)) K ×
      Matrix (Fin (n 2)) (Fin (n 2)) K × subrankTangentSubmodule K n r hr) ≃ₗ[K]
      ((∀ i : Fin 3, Matrix (Fin (n i)) (Fin (n i)) K) × subrankTangentSubmodule K n r hr) where
  toFun q := (vec3Fam q.1 q.2.1 q.2.2.1, q.2.2.2)
  invFun p := (p.1 0, p.1 1, p.1 2, p.2)
  map_add' _ _ := Prod.ext (funext fun i ↦ by fin_cases i <;> rfl) rfl
  map_smul' _ _ := Prod.ext (funext fun i ↦ by fin_cases i <;> rfl) rfl
  left_inv := fun ⟨_, _, _, _⟩ ↦ rfl
  right_inv := fun ⟨M, _⟩ ↦ Prod.ext (vec3Fam_eta M) rfl

private lemma diffPsi3_toFun_eq {K : Type*} [Field K] {n : Fin 3 → ℕ} {r : ℕ} {hr : ∀ i, r ≤ n i}
    (g₁ : GL (Fin (n 0)) K) (g₂ : GL (Fin (n 1)) K) (g₃ : GL (Fin (n 2)) K)
    (T : (∀ i : Fin 3, Fin (n i)) → K)
    (p : Matrix (Fin (n 0)) (Fin (n 0)) K × Matrix (Fin (n 1)) (Fin (n 1)) K ×
      Matrix (Fin (n 2)) (Fin (n 2)) K × subrankTangentSubmodule K n r hr) :
    (coordMatAction (vec3Fam (α := fun i : Fin 3 ↦ Matrix (Fin (n i)) (Fin (n i)) K)
        p.1 g₂.val g₃.val) T +
      coordMatAction (vec3Fam (α := fun i : Fin 3 ↦ Matrix (Fin (n i)) (Fin (n i)) K)
        g₁.val p.2.1 g₃.val) T +
      coordMatAction (vec3Fam (α := fun i : Fin 3 ↦ Matrix (Fin (n i)) (Fin (n i)) K)
        g₁.val g₂.val p.2.2.1) T) +
      glPiAction K (vec3Fam g₁ g₂ g₃) p.2.2.2.1 =
      diffPsi K n r hr (vec3Fam g₁ g₂ g₃) T (vec3DomEquiv K n r hr p) := by
  rw [diffPsi_apply, Fin.sum_univ_three]
  have hupd (i : Fin 3) (M : Matrix (Fin (n i)) (Fin (n i)) K) :
      Function.update (fun j ↦ ((vec3Fam (α := fun k ↦ GL (Fin (n k)) K) g₁ g₂ g₃ j :
        GL (Fin (n j)) K) : Matrix (Fin (n j)) (Fin (n j)) K)) i M =
        Function.update (vec3Fam (α := fun j ↦ Matrix (Fin (n j)) (Fin (n j)) K)
          g₁.val g₂.val g₃.val) i M := by ext j; fin_cases j <;> rfl
  simp only [vec3DomEquiv, LinearEquiv.coe_mk, hupd]
  congr 1; congr 1
  · congr 1
    · exact congrArg (coordMatAction · T) (funext fun j ↦ by fin_cases j <;> rfl)
    · exact congrArg (coordMatAction · T) (funext fun j ↦ by fin_cases j <;> rfl)
  · exact congrArg (coordMatAction · T) (funext fun j ↦ by fin_cases j <;> rfl)

/-- Three-tensor differential $(d\psi_r)_{(g_1, g_2, g_3, T)}$ sending $(A, B, C, S)$ to
$((A \otimes g_2 \otimes g_3) + (g_1 \otimes B \otimes g_3) + (g_1 \otimes g_2 \otimes C))T +
(g_1 \otimes g_2 \otimes g_3)S$. -/
noncomputable def diffPsi3 (K : Type*) [Field K] (n : Fin 3 → ℕ) (r : ℕ) (hr : ∀ i, r ≤ n i)
    (g₁ : GL (Fin (n 0)) K) (g₂ : GL (Fin (n 1)) K) (g₃ : GL (Fin (n 2)) K)
    (T : (∀ i : Fin 3, Fin (n i)) → K) :
    (Matrix (Fin (n 0)) (Fin (n 0)) K × Matrix (Fin (n 1)) (Fin (n 1)) K ×
      Matrix (Fin (n 2)) (Fin (n 2)) K × subrankTangentSubmodule K n r hr) →ₗ[K]
      ((∀ i : Fin 3, Fin (n i)) → K) where
  toFun p :=
    (coordMatAction (vec3Fam (α := fun i : Fin 3 ↦ Matrix (Fin (n i)) (Fin (n i)) K)
        p.1 g₂.val g₃.val) T +
      coordMatAction (vec3Fam (α := fun i : Fin 3 ↦ Matrix (Fin (n i)) (Fin (n i)) K)
        g₁.val p.2.1 g₃.val) T +
      coordMatAction (vec3Fam (α := fun i : Fin 3 ↦ Matrix (Fin (n i)) (Fin (n i)) K)
        g₁.val g₂.val p.2.2.1) T) +
      glPiAction K (vec3Fam g₁ g₂ g₃) p.2.2.2.1
  map_add' _ _ := by simp only [diffPsi3_toFun_eq, map_add]
  map_smul' _ _ := by simp only [diffPsi3_toFun_eq, map_smul, RingHom.id_apply]

theorem diffPsi3_def (K : Type*) [Field K] (n : Fin 3 → ℕ) (r : ℕ) (hr : ∀ i, r ≤ n i)
    (g₁ : GL (Fin (n 0)) K) (g₂ : GL (Fin (n 1)) K) (g₃ : GL (Fin (n 2)) K)
    (T : (∀ i : Fin 3, Fin (n i)) → K)
    (p : Matrix (Fin (n 0)) (Fin (n 0)) K × Matrix (Fin (n 1)) (Fin (n 1)) K ×
      Matrix (Fin (n 2)) (Fin (n 2)) K × subrankTangentSubmodule K n r hr) :
    diffPsi3 K n r hr g₁ g₂ g₃ T p =
      (coordMatAction (vec3Fam (α := fun i : Fin 3 ↦ Matrix (Fin (n i)) (Fin (n i)) K)
          p.1 g₂.val g₃.val) T +
        coordMatAction (vec3Fam (α := fun i : Fin 3 ↦ Matrix (Fin (n i)) (Fin (n i)) K)
          g₁.val p.2.1 g₃.val) T +
        coordMatAction (vec3Fam (α := fun i : Fin 3 ↦ Matrix (Fin (n i)) (Fin (n i)) K)
          g₁.val g₂.val p.2.2.1) T) + glPiAction K (vec3Fam g₁ g₂ g₃) p.2.2.2.1 := by rfl

@[simp, grind =] theorem diffPsi3_apply {K : Type*} [Field K] {n : Fin 3 → ℕ} {r : ℕ}
    {hr : ∀ i, r ≤ n i} (g₁ : GL (Fin (n 0)) K) (g₂ : GL (Fin (n 1)) K) (g₃ : GL (Fin (n 2)) K)
    (T : (∀ i : Fin 3, Fin (n i)) → K) (A : Matrix (Fin (n 0)) (Fin (n 0)) K)
    (B : Matrix (Fin (n 1)) (Fin (n 1)) K) (C : Matrix (Fin (n 2)) (Fin (n 2)) K)
    (S : subrankTangentSubmodule K n r hr) :
    diffPsi3 K n r hr g₁ g₂ g₃ T (A, B, C, S) =
      (coordMatAction (vec3Fam (α := fun i : Fin 3 ↦ Matrix (Fin (n i)) (Fin (n i)) K)
          A g₂.val g₃.val) T +
        coordMatAction (vec3Fam (α := fun i : Fin 3 ↦ Matrix (Fin (n i)) (Fin (n i)) K)
          g₁.val B g₃.val) T +
        coordMatAction (vec3Fam (α := fun i : Fin 3 ↦ Matrix (Fin (n i)) (Fin (n i)) K)
          g₁.val g₂.val C) T) + glPiAction K (vec3Fam g₁ g₂ g₃) S.1 := by rfl

theorem diffPsi3_eq_diffPsi {K : Type*} [Field K] {n : Fin 3 → ℕ} {r : ℕ} {hr : ∀ i, r ≤ n i}
    (g₁ : GL (Fin (n 0)) K) (g₂ : GL (Fin (n 1)) K) (g₃ : GL (Fin (n 2)) K)
    (T : (∀ i : Fin 3, Fin (n i)) → K) (A : Matrix (Fin (n 0)) (Fin (n 0)) K)
    (B : Matrix (Fin (n 1)) (Fin (n 1)) K) (C : Matrix (Fin (n 2)) (Fin (n 2)) K)
    (S : subrankTangentSubmodule K n r hr) :
    diffPsi3 K n r hr g₁ g₂ g₃ T (A, B, C, S) =
      diffPsi K n r hr (vec3Fam g₁ g₂ g₃) T (vec3Fam A B C, S) :=
  diffPsi3_toFun_eq g₁ g₂ g₃ T (A, B, C, S)

theorem range_diffPsi3_eq_range_diffPsi {K : Type*} [Field K] (n : Fin 3 → ℕ) (r : ℕ)
    (hr : ∀ i, r ≤ n i) (g₁ : GL (Fin (n 0)) K) (g₂ : GL (Fin (n 1)) K) (g₃ : GL (Fin (n 2)) K)
    (T : (∀ i : Fin 3, Fin (n i)) → K) :
    LinearMap.range (diffPsi3 K n r hr g₁ g₂ g₃ T) =
      LinearMap.range (diffPsi K n r hr (vec3Fam g₁ g₂ g₃) T) := by
  have hcomp : diffPsi3 K n r hr g₁ g₂ g₃ T =
      (diffPsi K n r hr (vec3Fam g₁ g₂ g₃) T).comp (vec3DomEquiv K n r hr).toLinearMap :=
    LinearMap.ext (diffPsi3_toFun_eq g₁ g₂ g₃ T)
  rw [hcomp, LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _)]

/-! ### Affine basic-open Jacobian bridge for $\psi_r$ -/

/-- Off-diagonal predicate inside the top-left $r^\iota$ subtensor for the affine chart of
$\psi_r$. -/
def isDiffPsiOffDiag {ι : Type*} (n : ι → ℕ) (r : ℕ) (y : ∀ i, Fin (n i)) : Prop :=
  (∀ i, (y i : ℕ) < r) ∧ ¬ ∀ i j, (y i : ℕ) = (y j : ℕ)

theorem isDiffPsiOffDiag_def {ι : Type*} (n : ι → ℕ) (r : ℕ) (y : ∀ i, Fin (n i)) :
    isDiffPsiOffDiag n r y = ((∀ i, (y i : ℕ) < r) ∧ ¬ ∀ i j, (y i : ℕ) = (y j : ℕ)) := by rfl

instance instDecidablePredIsDiffPsiOffDiag {ι : Type*} [Fintype ι] (n : ι → ℕ) (r : ℕ) :
    DecidablePred (isDiffPsiOffDiag n r) :=
  fun y ↦ inferInstanceAs (Decidable ((∀ i, (y i : ℕ) < r) ∧ ¬ ∀ i j, (y i : ℕ) = (y j : ℕ)))

/-- Coordinate index type for the affine basic-open parametrization of $\psi_r$. -/
abbrev diffPsiCoordIndex {ι : Type*} (n : ι → ℕ) (r : ℕ) : Type _ :=
  (Σ i : ι, Fin (n i) × Fin (n i)) ⊕ {y : ∀ i, Fin (n i) // ¬ isDiffPsiOffDiag n r y}

theorem not_isDiffPsiOffDiag_diag {ι : Type*} {n : ι → ℕ} {r : ℕ} (hr : ∀ i, r ≤ n i)
    (a : Fin r) : ¬ isDiffPsiOffDiag n r (fun i ↦ Fin.castLE (hr i) a) :=
  fun ⟨_, hne⟩ ↦ hne fun _ _ ↦ rfl

private lemma apply_eq_zero_of_isDiffPsiOffDiag {K ι : Type*} [CommSemiring K] {n : ι → ℕ}
    {r : ℕ} {hr : ∀ i, r ≤ n i} {S : (∀ i, Fin (n i)) → K}
    (hS : S ∈ subrankTangentSubmodule K n r hr) {y : ∀ i, Fin (n i)}
    (hy : isDiffPsiOffDiag n r y) : S y = 0 := by
  rcases hy with ⟨hlt, hne⟩
  have hcast : (fun i ↦ Fin.castLE (hr i) ⟨y i, hlt i⟩) = y := funext fun _ ↦ rfl
  exact hcast ▸ hS (fun i ↦ ⟨y i, hlt i⟩) fun h ↦ hne fun i j ↦ congrArg Fin.val (h i j)

private lemma isDiffPsiOffDiag_castLE {ι : Type*} {n : ι → ℕ} {r : ℕ} (hr : ∀ i, r ≤ n i)
    {x : ι → Fin r} (hx : ¬ ∀ i j, x i = x j) :
    isDiffPsiOffDiag n r (fun i ↦ Fin.castLE (hr i) (x i)) :=
  ⟨fun i ↦ (x i).2, fun h ↦ hx fun i j ↦ Fin.ext (h i j)⟩

/-- Canonical `K`-linear equivalence identifying the tangent space domain
`(∀ i, Matrix (Fin (n i)) (Fin (n i)) K) × subrankTangentSubmodule K n r hr` with
`diffPsiCoordIndex n r → K`. -/
def diffPsiDomEquiv (K : Type*) [CommSemiring K] {ι : Type*} [Fintype ι] (n : ι → ℕ) (r : ℕ)
    (hr : ∀ i, r ≤ n i) :
    ((∀ i, Matrix (Fin (n i)) (Fin (n i)) K) × subrankTangentSubmodule K n r hr) ≃ₗ[K]
      (diffPsiCoordIndex n r → K) where
  toFun p := Sum.elim (fun ⟨i, a, b⟩ ↦ p.1 i a b) (fun y ↦ p.2.1 y.1)
  invFun u :=
    (fun i ↦ Matrix.of fun a b ↦ u (Sum.inl ⟨i, a, b⟩),
      ⟨fun y ↦ if hy : isDiffPsiOffDiag n r y then 0 else u (Sum.inr ⟨y, hy⟩),
        fun _ hx ↦ by
          dsimp only; split_ifs with hy
          · rfl
          · exact (hy (isDiffPsiOffDiag_castLE hr hx)).elim⟩)
  map_add' _ _ := by ext k; cases k <;> rfl
  map_smul' _ _ := by ext k; cases k <;> rfl
  left_inv p := by
    refine Prod.ext (funext fun _ ↦ Matrix.ext fun _ _ ↦ rfl) (Subtype.ext <| funext fun y ↦ ?_)
    dsimp only; split_ifs with hy
    · exact (apply_eq_zero_of_isDiffPsiOffDiag p.2.2 hy).symm
    · rfl
  right_inv u := by
    ext k; cases k with
    | inl _ => rfl
    | inr y =>
      change (if hy : isDiffPsiOffDiag n r y.1 then 0 else u (Sum.inr ⟨y.1, hy⟩)) = u (Sum.inr y)
      split_ifs with hy
      · exact (y.2 hy).elim
      · rfl

@[simp, grind =] theorem diffPsiDomEquiv_inl {K ι : Type*} [CommSemiring K] [Fintype ι]
    {n : ι → ℕ} {r : ℕ} {hr : ∀ i, r ≤ n i}
    (p : (∀ i, Matrix (Fin (n i)) (Fin (n i)) K) × subrankTangentSubmodule K n r hr)
    (i : ι) (a b : Fin (n i)) :
    diffPsiDomEquiv K n r hr p (Sum.inl ⟨i, a, b⟩) = p.1 i a b := by rfl
@[simp, grind =] theorem diffPsiDomEquiv_inr {K ι : Type*} [CommSemiring K] [Fintype ι]
    {n : ι → ℕ} {r : ℕ} {hr : ∀ i, r ≤ n i}
    (p : (∀ i, Matrix (Fin (n i)) (Fin (n i)) K) × subrankTangentSubmodule K n r hr)
    (y : {y : ∀ i, Fin (n i) // ¬ isDiffPsiOffDiag n r y}) :
    diffPsiDomEquiv K n r hr p (Sum.inr y) = p.2.1 y.1 := by rfl

/-- Coordinate point in `diffPsiCoordIndex n r → K` associated to `(g, T)`. -/
def diffPsiCoordPoint (K : Type*) [CommSemiring K] {ι : Type*} (n : ι → ℕ) (r : ℕ)
    (g : ∀ i, GL (Fin (n i)) K) (T : (∀ i, Fin (n i)) → K) : diffPsiCoordIndex n r → K :=
  Sum.elim (fun ⟨i, a, b⟩ ↦ (g i : Matrix (Fin (n i)) (Fin (n i)) K) a b) (fun y ↦ T y.1)
theorem diffPsiCoordPoint_def (K : Type*) [CommSemiring K] {ι : Type*} (n : ι → ℕ) (r : ℕ)
    (g : ∀ i, GL (Fin (n i)) K) (T : (∀ i, Fin (n i)) → K) :
    diffPsiCoordPoint K n r g T = Sum.elim
      (fun ⟨i, a, b⟩ ↦ (g i : Matrix (Fin (n i)) (Fin (n i)) K) a b) (fun y ↦ T y.1) := by rfl

/-- Polynomial map representing $\psi_r$ on `diffPsiCoordIndex n r → K`. -/
noncomputable def diffPsiPolyMap (K : Type*) [CommRing K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ι → ℕ) (r : ℕ) : (∀ i, Fin (n i)) → MvPolynomial (diffPsiCoordIndex n r) K :=
  fun x ↦ ∑ y : ∀ i, Fin (n i), (∏ i : ι, MvPolynomial.X (Sum.inl ⟨i, x i, y i⟩)) *
    if hy : isDiffPsiOffDiag n r y then 0 else MvPolynomial.X (Sum.inr ⟨y, hy⟩)

/-- Principal open polynomial `(∏_i det(A_i)) * (∏_a T_{a, ..., a})` cutting out the domain of
$\psi_r$ inside `diffPsiCoordIndex n r → K`. -/
noncomputable def diffPsiNonvanishingPoly (K : Type*) [CommRing K] {ι : Type*} [Fintype ι]
    (n : ι → ℕ) (r : ℕ) (hr : ∀ i, r ≤ n i) : MvPolynomial (diffPsiCoordIndex n r) K :=
  (∏ i : ι, (Matrix.of fun a b : Fin (n i) ↦ MvPolynomial.X (Sum.inl ⟨i, a, b⟩)).det) *
    (∏ a : Fin r,
      MvPolynomial.X (Sum.inr ⟨fun i ↦ Fin.castLE (hr i) a, not_isDiffPsiOffDiag_diag hr a⟩))

theorem aeval_diffPsiNonvanishingPoly {K ι : Type*} [CommRing K] [Fintype ι]
    {n : ι → ℕ} {r : ℕ} (hr : ∀ i, r ≤ n i) (u : diffPsiCoordIndex n r → K) :
    MvPolynomial.aeval u (diffPsiNonvanishingPoly K n r hr) =
      (∏ i : ι, (Matrix.of fun a b : Fin (n i) ↦ u (Sum.inl ⟨i, a, b⟩)).det) *
        (∏ a : Fin r,
          u (Sum.inr ⟨fun i ↦ Fin.castLE (hr i) a, not_isDiffPsiOffDiag_diag hr a⟩)) := by
  rw [diffPsiNonvanishingPoly, map_mul, map_prod, map_prod]; congr 1
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    change (MvPolynomial.aeval u).toRingHom _ = _
    rw [RingHom.map_det]; exact congrArg Matrix.det (Matrix.ext fun _ _ ↦ by simp)
  · exact Finset.prod_congr rfl fun _ _ ↦ by simp

theorem diffPsiNonvanishingPoly_ne_zero {K ι : Type*} [CommRing K] [Nontrivial K] [Fintype ι]
    {n : ι → ℕ} {r : ℕ} (hr : ∀ i, r ≤ n i) : diffPsiNonvanishingPoly K n r hr ≠ 0 := fun h0 ↦ by
  let u₀ : diffPsiCoordIndex n r → K :=
    Sum.elim (fun ⟨_, a, b⟩ ↦ if a = b then 1 else 0) (fun _ ↦ 1)
  have hev : MvPolynomial.aeval u₀ (diffPsiNonvanishingPoly K n r hr) = 1 := by
    rw [aeval_diffPsiNonvanishingPoly]
    have hmat (i : ι) : (Matrix.of fun a b : Fin (n i) ↦ u₀ (Sum.inl ⟨i, a, b⟩)) = 1 := by
      ext a b; simp [u₀, Matrix.one_apply]
    simp_rw [hmat]; simp [u₀]
  rw [h0, map_zero] at hev; exact zero_ne_one hev

private lemma prod_inl_add_inr {K ι : Type*} [CommRing K] [DecidableEq ι] (s : Finset ι)
    (a b : ι → K) :
    (∏ i ∈ s, (TrivSqZeroExt.inl (a i) + TrivSqZeroExt.inr (b i) : TrivSqZeroExt K K)) =
      TrivSqZeroExt.inl (∏ i ∈ s, a i) +
        TrivSqZeroExt.inr (∑ i ∈ s, b i * ∏ j ∈ s.erase i, a j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    rw [Finset.prod_insert hk, ih, Finset.prod_insert hk, Finset.sum_insert hk,
      Finset.erase_insert hk]
    ext
    · simp
    · simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add,
        TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
        TrivSqZeroExt.fst_inr, add_zero, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
        MulOpposite.unop_op]
      have hsum : (∑ i ∈ s, b i * ∏ j ∈ (insert k s).erase i, a j) =
          a k * ∑ i ∈ s, b i * ∏ j ∈ s.erase i, a j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hki : k ≠ i := fun h ↦ hk (h ▸ hi)
        have hke : k ∉ s.erase i := fun h ↦ hk (Finset.mem_of_mem_erase h)
        rw [Finset.erase_insert_of_ne hki, Finset.prod_insert hke]; ring
      rw [hsum]; ring

/-- On the affine chart `diffPsiCoordIndex n r → K`, multiplication by the Jacobian matrix of
`diffPsiPolyMap` at `(g, T)` (`T ∈ Y_r`) agrees identically with `diffPsi K n r hr g T`. -/
theorem jacobiMatrixAt_diffPsiPolyMap_mulVec {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    {n : ι → ℕ} {r : ℕ} {hr : ∀ i, r ≤ n i} (g : ∀ i, GL (Fin (n i)) K)
    {T : (∀ i, Fin (n i)) → K} (hT : T ∈ subrankTangentSubmodule K n r hr)
    (w : (∀ i, Matrix (Fin (n i)) (Fin (n i)) K) × subrankTangentSubmodule K n r hr) :
    (TauCeti.jacobiMatrixAt (diffPsiPolyMap K n r)
      (diffPsiCoordPoint K n r g T)).mulVec (diffPsiDomEquiv K n r hr w) =
      diffPsi K n r hr g T w := by
  ext x
  rw [TauCeti.jacobiMatrixAt_mulVec_apply_eq_snd_aeval, diffPsiPolyMap, map_sum,
    TrivSqZeroExt.snd_sum]
  have hterm (y : ∀ i, Fin (n i)) :
      ((MvPolynomial.aeval fun k ↦
          TrivSqZeroExt.inl (diffPsiCoordPoint K n r g T k) +
            TrivSqZeroExt.inr (diffPsiDomEquiv K n r hr w k) :
            MvPolynomial (diffPsiCoordIndex n r) K →ₐ[K] TrivSqZeroExt K K)
        ((∏ i : ι, MvPolynomial.X (Sum.inl ⟨i, x i, y i⟩)) *
          if hy : isDiffPsiOffDiag n r y then 0 else MvPolynomial.X (Sum.inr ⟨y, hy⟩))).snd =
      (∑ i : ι, (∏ j : ι, Function.update
          (fun j ↦ (g j : Matrix (Fin (n j)) (Fin (n j)) K)) i (w.1 i) j (x j) (y j)) * T y) +
        (∏ i : ι, (g i : Matrix (Fin (n i)) (Fin (n i)) K) (x i) (y i)) * w.2.1 y := by
    have hrhs : ((MvPolynomial.aeval fun k ↦
          TrivSqZeroExt.inl (diffPsiCoordPoint K n r g T k) +
            TrivSqZeroExt.inr (diffPsiDomEquiv K n r hr w k) :
            MvPolynomial (diffPsiCoordIndex n r) K →ₐ[K] TrivSqZeroExt K K)
        (if hy : isDiffPsiOffDiag n r y then 0 else MvPolynomial.X (Sum.inr ⟨y, hy⟩))) =
        TrivSqZeroExt.inl (T y) + TrivSqZeroExt.inr (w.2.1 y) := by
      split_ifs with hy
      · simp [apply_eq_zero_of_isDiffPsiOffDiag hT hy, apply_eq_zero_of_isDiffPsiOffDiag w.2.2 hy]
      · simp [diffPsiCoordPoint]
    rw [map_mul, hrhs, map_prod]
    simp only [MvPolynomial.aeval_X, diffPsiCoordPoint_def, Sum.elim_inl, diffPsiDomEquiv_inl]
    rw [prod_inl_add_inr Finset.univ]
    simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
      TrivSqZeroExt.fst_inr, add_zero, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
      TrivSqZeroExt.snd_inr, zero_add, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op]
    have hupd : (∑ i : ι, (∏ j : ι, Function.update
          (fun j ↦ (g j : Matrix (Fin (n j)) (Fin (n j)) K)) i (w.1 i) j (x j) (y j)) * T y) =
        (∑ i : ι, w.1 i (x i) (y i) *
          ∏ j ∈ Finset.univ.erase i, (g j : Matrix (Fin (n j)) (Fin (n j)) K) (x j) (y j)) *
          T y := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [prod_update_erase]
    rw [hupd]; ring
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_comm, diffPsi_apply, Pi.add_apply, Finset.sum_apply,
    glPiAction_apply]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ (coordMatAction_apply _ _ _).symm

/-- For any `(g, T)` with `T ∈ subrankSupportSpace K n r hr`, full range of `diffPsi K n r hr g T`
is equivalent to surjectivity of `TauCeti.jacobiMatrixAt` at `diffPsiCoordPoint K n r g T`. -/
theorem range_diffPsi_eq_top_iff_mulVec_surjective_jacobiMatrixAt {K ι : Type*} [Field K]
    [Fintype ι] [DecidableEq ι] {n : ι → ℕ} {r : ℕ} {hr : ∀ i, r ≤ n i}
    (g : ∀ i, GL (Fin (n i)) K) {T : (∀ i, Fin (n i)) → K}
    (hT : T ∈ subrankSupportSpace K n r hr) :
    MvPolynomial.aeval (diffPsiCoordPoint K n r g T) (diffPsiNonvanishingPoly K n r hr) ≠ 0 ∧
      (LinearMap.range (diffPsi K n r hr g T) = ⊤ ↔
        (TauCeti.jacobiMatrixAt (diffPsiPolyMap K n r)
          (diffPsiCoordPoint K n r g T)).mulVec.Surjective) := by
  obtain ⟨hTY, hTD⟩ := mem_subrankSupportSpace_iff_mem_subrankTangentSubmodule.mp hT
  refine ⟨?_, ?_⟩
  · rw [aeval_diffPsiNonvanishingPoly]
    have hmat (i : ι) : (Matrix.of fun a b : Fin (n i) ↦
        diffPsiCoordPoint K n r g T (Sum.inl ⟨i, a, b⟩)) =
        (g i : Matrix (Fin (n i)) (Fin (n i)) K) := by ext; rfl
    simp_rw [hmat]; simp only [diffPsiCoordPoint_def, Sum.elim_inr]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (g i).det_ne_zero)
      (Finset.prod_ne_zero_iff.mpr fun a _ ↦ hTD a)
  · rw [LinearMap.range_eq_top]
    constructor <;> intro h U <;> obtain ⟨w, hw⟩ := h U
    · exact ⟨diffPsiDomEquiv K n r hr w, (jacobiMatrixAt_diffPsiPolyMap_mulVec g hTY w).trans hw⟩
    · refine ⟨(diffPsiDomEquiv K n r hr).symm w, ?_⟩
      rw [← jacobiMatrixAt_diffPsiPolyMap_mulVec g hTY, LinearEquiv.apply_symm_apply, hw]

/-! ### Generic full-rank differential, characteristic-zero converse, and equivariance -/

/-- Open domain `{ (M, T) | (∀ i, IsUnit (M i).det) ∧ T.1 ∈ X_r }` in `(∀ i, Mat_{n_i}) × Y_r`. -/
def diffPsiOpenDomain (K : Type*) [Field K] {ι : Type*} (n : ι → ℕ) (r : ℕ)
    (hr : ∀ i, r ≤ n i) :
    Set ((∀ i, Matrix (Fin (n i)) (Fin (n i)) K) × subrankTangentSubmodule K n r hr) :=
  {p | (∀ i, IsUnit (p.1 i).det) ∧ p.2.1 ∈ subrankSupportSpace K n r hr}
@[simp, grind =] theorem mem_diffPsiOpenDomain_iff {K ι : Type*} [Field K] {n : ι → ℕ} {r : ℕ}
    {hr : ∀ i, r ≤ n i}
    {p : (∀ i, Matrix (Fin (n i)) (Fin (n i)) K) × subrankTangentSubmodule K n r hr} :
    p ∈ diffPsiOpenDomain K n r hr ↔
      (∀ i, IsUnit (p.1 i).det) ∧ p.2.1 ∈ subrankSupportSpace K n r hr := by rfl

/-- Three-tensor open domain `{ (A, B, C, T) | IsUnit A.det ∧ IsUnit B.det ∧ IsUnit C.det ∧
T.1 ∈ X_r }`. -/
def diffPsi3OpenDomain (K : Type*) [Field K] (n : Fin 3 → ℕ) (r : ℕ) (hr : ∀ i, r ≤ n i) :
    Set (Matrix (Fin (n 0)) (Fin (n 0)) K × Matrix (Fin (n 1)) (Fin (n 1)) K ×
      Matrix (Fin (n 2)) (Fin (n 2)) K × subrankTangentSubmodule K n r hr) :=
  {p | IsUnit p.1.det ∧ IsUnit p.2.1.det ∧ IsUnit p.2.2.1.det ∧
    p.2.2.2.1 ∈ subrankSupportSpace K n r hr}
@[simp, grind =] theorem mem_diffPsi3OpenDomain_iff {K : Type*} [Field K] {n : Fin 3 → ℕ} {r : ℕ}
    {hr : ∀ i, r ≤ n i}
    {p : Matrix (Fin (n 0)) (Fin (n 0)) K × Matrix (Fin (n 1)) (Fin (n 1)) K ×
      Matrix (Fin (n 2)) (Fin (n 2)) K × subrankTangentSubmodule K n r hr} :
    p ∈ diffPsi3OpenDomain K n r hr ↔ IsUnit p.1.det ∧ IsUnit p.2.1.det ∧ IsUnit p.2.2.1.det ∧
      p.2.2.2.1 ∈ subrankSupportSpace K n r hr := by rfl

/-- Open support variety $X_r$ viewed as `{ T : Y_r | T.1 ∈ X_r }`. -/
def subrankSupportOpenSet (K : Type*) [Field K] {ι : Type*} (n : ι → ℕ) (r : ℕ)
    (hr : ∀ i, r ≤ n i) : Set (subrankTangentSubmodule K n r hr) :=
  {T | T.1 ∈ subrankSupportSpace K n r hr}
@[simp, grind =] theorem mem_subrankSupportOpenSet_iff {K ι : Type*} [Field K]
    {n : ι → ℕ} {r : ℕ} {hr : ∀ i, r ≤ n i} {T : subrankTangentSubmodule K n r hr} :
    T ∈ subrankSupportOpenSet K n r hr ↔ T.1 ∈ subrankSupportSpace K n r hr := by rfl

/-- Unit in `GL (Fin m) K` attached to a square matrix whose determinant is a unit. -/
noncomputable def glOfIsUnitDet {K : Type*} [CommRing K] {m : ℕ} (M : Matrix (Fin m) (Fin m) K)
    (hM : IsUnit M.det) : GL (Fin m) K :=
  ((Matrix.isUnit_iff_isUnit_det M).mpr hM).unit
@[simp] theorem coe_glOfIsUnitDet {K : Type*} [CommRing K] {m : ℕ}
    (M : Matrix (Fin m) (Fin m) K) (hM : IsUnit M.det) :
    (glOfIsUnitDet M hM : Matrix (Fin m) (Fin m) K) = M := IsUnit.unit_spec _

private lemma isOpen_affineZariski_aeval_ne_zero {K σ : Type*} [Field K] (p : MvPolynomial σ K) :
    @IsOpen (σ → K) (affineZariskiTopology K σ) {u | MvPolynomial.aeval u p ≠ 0} :=
  isOpen_affineZariski_iff.mpr ⟨Ideal.span {p}, by ext u; simp [MvPolynomial.zeroLocus_span]⟩

private lemma image_diffPsiPolyMap_basicOpen {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (hι : 2 ≤ Fintype.card ι) {n : ι → ℕ} {r : ℕ} (hr : ∀ i, r ≤ n i) :
    (fun u x ↦ MvPolynomial.aeval u (diffPsiPolyMap K n r x)) ''
        {u : diffPsiCoordIndex n r → K |
          MvPolynomial.aeval u (diffPsiNonvanishingPoly K n r hr) ≠ 0} =
      coordSubrankLocus K n r := by
  ext T; rw [mem_coordSubrankLocus_iff_exists_glPiAction_mem_subrankSupportSpace hι hr]
  have haeval (u : diffPsiCoordIndex n r → K) (x : ∀ i, Fin (n i)) :
      MvPolynomial.aeval u (diffPsiPolyMap K n r x) =
        ∑ y : ∀ i, Fin (n i), (∏ i : ι, u (Sum.inl ⟨i, x i, y i⟩)) *
          if hy : isDiffPsiOffDiag n r y then 0 else u (Sum.inr ⟨y, hy⟩) := by
    rw [diffPsiPolyMap, map_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [map_mul, map_prod]; split_ifs <;> simp
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [Set.mem_ofPred_eq, aeval_diffPsiNonvanishingPoly] at hu
    let A (i : ι) : GL (Fin (n i)) K := glOfIsUnitDet
      (Matrix.of fun a b : Fin (n i) ↦ u (Sum.inl ⟨i, a, b⟩))
      ((Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp hu).1 i (Finset.mem_univ i)).isUnit)
    let T' : (∀ i, Fin (n i)) → K :=
      fun y ↦ if hy : isDiffPsiOffDiag n r y then 0 else u (Sum.inr ⟨y, hy⟩)
    refine ⟨A, T', ⟨fun z hz ↦ ?_, fun a ↦ ?_⟩, ?_⟩
    · dsimp only [T']; split_ifs with hy
      · rfl
      · exact (hy (isDiffPsiOffDiag_castLE hr hz)).elim
    · have ha := Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp hu).2 a (Finset.mem_univ a)
      dsimp only [T']; split_ifs with hy
      · exact (not_isDiffPsiOffDiag_diag hr a hy).elim
      · exact ha
    · ext x; dsimp only; rw [glPiAction_apply, haeval]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      have hA : (∏ i : ι, (A i : Matrix _ _ K) (x i) (y i)) =
          ∏ i : ι, u (Sum.inl ⟨i, x i, y i⟩) :=
        Finset.prod_congr rfl fun i _ ↦ by simp [A]
      rw [hA]
  · rintro ⟨A, T', hT', rfl⟩
    refine ⟨diffPsiCoordPoint K n r A T',
      (range_diffPsi_eq_top_iff_mulVec_surjective_jacobiMatrixAt A hT').1, ?_⟩
    ext x; dsimp only; rw [haeval, glPiAction_apply]
    refine Finset.sum_congr rfl fun y _ ↦ ?_; split_ifs with hy
    · simp [apply_eq_zero_of_isDiffPsiOffDiag hT'.1 hy]
    · simp [diffPsiCoordPoint]

private lemma diffPsiOpenDomain_eq_preimage {K ι : Type*} [Field K] [Fintype ι]
    {n : ι → ℕ} {r : ℕ} (hr : ∀ i, r ≤ n i) :
    diffPsiOpenDomain K n r hr = diffPsiDomEquiv K n r hr ⁻¹'
      {u | MvPolynomial.aeval u (diffPsiNonvanishingPoly K n r hr) ≠ 0} := by
  ext p
  change ((∀ i, IsUnit (p.1 i).det) ∧ p.2.1 ∈ subrankSupportSpace K n r hr) ↔
    MvPolynomial.aeval (diffPsiDomEquiv K n r hr p) (diffPsiNonvanishingPoly K n r hr) ≠ 0
  rw [aeval_diffPsiNonvanishingPoly, mul_ne_zero_iff, Finset.prod_ne_zero_iff,
    Finset.prod_ne_zero_iff, mem_subrankSupportSpace_iff_mem_subrankTangentSubmodule]
  have hmat (i : ι) : (Matrix.of fun a b : Fin (n i) ↦
      diffPsiDomEquiv K n r hr p (Sum.inl ⟨i, a, b⟩)) = p.1 i := by ext; rfl
  simp_rw [hmat, isUnit_iff_ne_zero, diffPsiDomEquiv_inr]
  exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨fun i _ ↦ h1 i, fun a _ ↦ h2 a⟩,
    fun ⟨h1, h2⟩ ↦ ⟨fun i ↦ h1 i (Finset.mem_univ i), p.2.2, fun a ↦ h2 a (Finset.mem_univ a)⟩⟩

theorem isOpen_zariski_diffPsiOpenDomain {K ι : Type*} [Field K] [Finite ι]
    (n : ι → ℕ) (r : ℕ) (hr : ∀ i, r ≤ n i) :
    @IsOpen _ (Module.zariskiTopology K _) (diffPsiOpenDomain K n r hr) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let _ : TopologicalSpace ((∀ i, Matrix (Fin (n i)) (Fin (n i)) K) ×
    subrankTangentSubmodule K n r hr) := Module.zariskiTopology K _
  let _ : TopologicalSpace (diffPsiCoordIndex n r → K) := affineZariskiTopology K _
  rw [diffPsiOpenDomain_eq_preimage hr]
  exact (isOpen_affineZariski_aeval_ne_zero _).preimage
    (Module.isHomeomorph_zariski_of_linearEquiv (diffPsiDomEquiv K n r hr)).continuous

theorem isOpen_zariski_subrankSupportOpenSet {K ι : Type*} [Field K] [Finite ι]
    (n : ι → ℕ) (r : ℕ) (hr : ∀ i, r ≤ n i) :
    @IsOpen _ (Module.zariskiTopology K _) (subrankSupportOpenSet K n r hr) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let _ : TopologicalSpace (subrankTangentSubmodule K n r hr) := Module.zariskiTopology K _
  let φ (a : Fin r) : Module.Dual K (subrankTangentSubmodule K n r hr) :=
    (LinearMap.proj (fun i ↦ Fin.castLE (hr i) a)).comp (subrankTangentSubmodule K n r hr).subtype
  have heq : subrankSupportOpenSet K n r hr =
      ⋂ a : Fin r, {T : subrankTangentSubmodule K n r hr | φ a T ≠ 0} := by
    ext T
    rw [mem_subrankSupportOpenSet_iff, mem_subrankSupportSpace_iff_mem_subrankTangentSubmodule,
      Set.mem_iInter]
    exact ⟨fun h a ↦ h.2 a, fun h ↦ ⟨T.2, h⟩⟩
  rw [heq]; exact isOpen_iInter_of_finite fun a ↦ Module.isOpen_zariski_ker_compl (φ a)

theorem nonempty_subrankSupportOpenSet {K ι : Type*} [Field K]
    (n : ι → ℕ) (r : ℕ) (hr : ∀ i, r ≤ n i) :
    (subrankSupportOpenSet K n r hr).Nonempty := by
  classical
  let T₀ : (∀ i, Fin (n i)) → K := fun y ↦
    if ∃ a : Fin r, y = fun i ↦ Fin.castLE (hr i) a then 1 else 0
  have hT₀Y : T₀ ∈ subrankTangentSubmodule K n r hr := fun x hx ↦ by
    refine ite_eq_right_iff.mpr ?_; rintro ⟨a, ha⟩
    exact (hx fun i j ↦ (Fin.castLE_injective (hr i) (congrFun ha i)).trans
      (Fin.castLE_injective (hr j) (congrFun ha j)).symm).elim
  refine ⟨⟨T₀, hT₀Y⟩, mem_subrankSupportOpenSet_iff.mpr ?_⟩
  rw [mem_subrankSupportSpace_iff_mem_subrankTangentSubmodule]
  refine ⟨hT₀Y, fun a ↦ ?_⟩
  change T₀ (fun i ↦ Fin.castLE (hr i) a) ≠ 0
  rw [show T₀ (fun i ↦ Fin.castLE (hr i) a) = 1 from
    ite_eq_left_iff.mpr fun h ↦ (h ⟨a, rfl⟩).elim]
  exact one_ne_zero

/-- Over an infinite field, full range of `diffPsi K n r hr g T` at `(g, T)` (`T ∈ X_r`) implies
`r ≤ genericSubrank K n`. -/
theorem le_genericSubrank_of_range_diffPsi_eq_top {K ι : Type*} [Field K] [Infinite K] [Fintype ι]
    (hι : 2 ≤ Fintype.card ι) {n : ι → ℕ} {r : ℕ} (hr : ∀ i, r ≤ n i)
    (g : ∀ i, GL (Fin (n i)) K) {T : (∀ i, Fin (n i)) → K} (hT : T ∈ subrankSupportSpace K n r hr)
    (hrange : LinearMap.range (diffPsi K n r hr g T) = ⊤) : r ≤ genericSubrank K n := by
  classical
  obtain ⟨hne, hiff⟩ := range_diffPsi_eq_top_iff_mulVec_surjective_jacobiMatrixAt g hT
  have hdense := dense_image_basicOpen_of_mulVec_surjective_jacobiMatrixAt
    (diffPsiPolyMap K n r) (diffPsiNonvanishingPoly_ne_zero hr)
    ⟨diffPsiCoordPoint K n r g T, hne, hiff.mp hrange⟩
  rw [image_diffPsiPolyMap_basicOpen hι hr] at hdense
  exact (le_genericSubrank_iff hι n).mpr hdense

/-- Over an infinite field, full range of `diffPsi` on a nonempty Zariski-open subset of
`diffPsiOpenDomain K n r hr` implies `r ≤ genericSubrank K n`. -/
theorem le_genericSubrank_of_isOpen_range_diffPsi_eq_top {K ι : Type*} [Field K] [Infinite K]
    [Fintype ι] (hι : 2 ≤ Fintype.card ι) {n : ι → ℕ} {r : ℕ} (hr : ∀ i, r ≤ n i)
    {U : Set (diffPsiOpenDomain K n r hr)}
    (_hU : @IsOpen _ (@instTopologicalSpaceSubtype _ _ (Module.zariskiTopology K _)) U)
    (hne : U.Nonempty)
    (hrange : ∀ p ∈ U, LinearMap.range (diffPsi K n r hr
      (fun i ↦ glOfIsUnitDet (p.1.1 i) ((mem_diffPsiOpenDomain_iff.mp p.2).1 i)) p.1.2.1) = ⊤) :
    r ≤ genericSubrank K n :=
  let ⟨p, hp⟩ := hne
  le_genericSubrank_of_range_diffPsi_eq_top hι hr _ (mem_diffPsiOpenDomain_iff.mp p.2).2
    (hrange p hp)

/-- Over a field of characteristic zero, `r ≤ genericSubrank K n` holds iff `diffPsi` is
surjective on a nonempty Zariski-open subset of `diffPsiOpenDomain K n r hr`. -/
theorem le_genericSubrank_iff_exists_isOpen_range_diffPsi_eq_top {K ι : Type*} [Field K]
    [CharZero K] [Fintype ι] (hι : 2 ≤ Fintype.card ι) {n : ι → ℕ} (r : ℕ) (hr : ∀ i, r ≤ n i) :
    r ≤ genericSubrank K n ↔
      ∃ U : Set (diffPsiOpenDomain K n r hr),
        @IsOpen _ (@instTopologicalSpaceSubtype _ _ (Module.zariskiTopology K _)) U ∧
        U.Nonempty ∧ ∀ p ∈ U, LinearMap.range (diffPsi K n r hr
          (fun i ↦ glOfIsUnitDet (p.1.1 i) ((mem_diffPsiOpenDomain_iff.mp p.2).1 i))
          p.1.2.1) = ⊤ := by
  classical
  refine ⟨fun hle ↦ ?_, fun ⟨U, hU, hne, hrange⟩ ↦
    le_genericSubrank_of_isOpen_range_diffPsi_eq_top hι hr hU hne hrange⟩
  have hdense : @Dense _ (affineZariskiTopology K _) (coordSubrankLocus K n r) :=
    (le_genericSubrank_iff hι n).mp hle
  rw [← image_diffPsiPolyMap_basicOpen hι hr] at hdense
  obtain ⟨V, hVopen, ⟨v₀, hv₀⟩, hVsub, hVsurj⟩ :=
    exists_nonempty_isOpen_mulVec_surjective_jacobiMatrixAt_of_dense_image
      (diffPsiPolyMap K n r) (diffPsiNonvanishingPoly_ne_zero hr) hdense
  let e := diffPsiDomEquiv K n r hr
  let _ : TopologicalSpace ((∀ i, Matrix (Fin (n i)) (Fin (n i)) K) ×
    subrankTangentSubmodule K n r hr) := Module.zariskiTopology K _
  let _ : TopologicalSpace (diffPsiCoordIndex n r → K) := affineZariskiTopology K _
  have hWopen : IsOpen (e ⁻¹' V) :=
    hVopen.preimage (Module.isHomeomorph_zariski_of_linearEquiv e).continuous
  have hp₀_dom : e.symm v₀ ∈ diffPsiOpenDomain K n r hr := by
    rw [diffPsiOpenDomain_eq_preimage hr, Set.mem_preimage, e.apply_symm_apply]; exact hVsub hv₀
  refine ⟨Subtype.val ⁻¹' (e ⁻¹' V), hWopen.preimage continuous_subtype_val,
    ⟨⟨e.symm v₀, hp₀_dom⟩, by simpa using hv₀⟩, fun p hp ↦ ?_⟩
  have heq_pt : diffPsiCoordPoint K n r
      (fun i ↦ glOfIsUnitDet (p.1.1 i) ((mem_diffPsiOpenDomain_iff.mp p.2).1 i)) p.1.2.1 =
      e p.1 := by
    ext k; rcases k with ⟨i, a, b⟩ | y <;> [simp [diffPsiCoordPoint, e]; rfl]
  exact (range_diffPsi_eq_top_iff_mulVec_surjective_jacobiMatrixAt _
    (mem_diffPsiOpenDomain_iff.mp p.2).2).2.mpr (heq_pt ▸ hVsurj (e p.1) hp)

/-- Three-tensor specialization of `le_genericSubrank_of_range_diffPsi_eq_top`. -/
theorem le_genericSubrank_of_range_diffPsi3_eq_top {K : Type*} [Field K] [Infinite K]
    {n : Fin 3 → ℕ} {r : ℕ} (hr : ∀ i, r ≤ n i)
    (g₁ : GL (Fin (n 0)) K) (g₂ : GL (Fin (n 1)) K) (g₃ : GL (Fin (n 2)) K)
    {T : (∀ i : Fin 3, Fin (n i)) → K} (hT : T ∈ subrankSupportSpace K n r hr)
    (hrange : LinearMap.range (diffPsi3 K n r hr g₁ g₂ g₃ T) = ⊤) : r ≤ genericSubrank K n :=
  le_genericSubrank_of_range_diffPsi_eq_top (by decide) hr (vec3Fam g₁ g₂ g₃) hT
    ((range_diffPsi3_eq_range_diffPsi n r hr g₁ g₂ g₃ T).symm.trans hrange)

/-- Three-tensor generic full-rank differential lower bound. -/
theorem le_genericSubrank_of_isOpen_range_diffPsi3_eq_top {K : Type*} [Field K] [Infinite K]
    {n : Fin 3 → ℕ} {r : ℕ} (hr : ∀ i, r ≤ n i) {U : Set (diffPsi3OpenDomain K n r hr)}
    (_hU : @IsOpen _ (@instTopologicalSpaceSubtype _ _ (Module.zariskiTopology K _)) U)
    (hne : U.Nonempty)
    (hrange : ∀ p ∈ U, LinearMap.range (diffPsi3 K n r hr
      (glOfIsUnitDet p.1.1 (mem_diffPsi3OpenDomain_iff.mp p.2).1)
      (glOfIsUnitDet p.1.2.1 (mem_diffPsi3OpenDomain_iff.mp p.2).2.1)
      (glOfIsUnitDet p.1.2.2.1 (mem_diffPsi3OpenDomain_iff.mp p.2).2.2.1) p.1.2.2.2.1) = ⊤) :
    r ≤ genericSubrank K n :=
  let ⟨p, hp⟩ := hne
  le_genericSubrank_of_range_diffPsi3_eq_top hr _ _ _ (mem_diffPsi3OpenDomain_iff.mp p.2).2.2.2
    (hrange p hp)

/-- Three-tensor characteristic-zero equivalence between `r ≤ genericSubrank K n` and generic
surjectivity of `diffPsi3`. -/
theorem le_genericSubrank_iff_exists_isOpen_range_diffPsi3_eq_top {K : Type*} [Field K]
    [CharZero K] {n : Fin 3 → ℕ} (r : ℕ) (hr : ∀ i, r ≤ n i) :
    r ≤ genericSubrank K n ↔
      ∃ U : Set (diffPsi3OpenDomain K n r hr),
        @IsOpen _ (@instTopologicalSpaceSubtype _ _ (Module.zariskiTopology K _)) U ∧
        U.Nonempty ∧ ∀ p ∈ U, LinearMap.range (diffPsi3 K n r hr
          (glOfIsUnitDet p.1.1 (mem_diffPsi3OpenDomain_iff.mp p.2).1)
          (glOfIsUnitDet p.1.2.1 (mem_diffPsi3OpenDomain_iff.mp p.2).2.1)
          (glOfIsUnitDet p.1.2.2.1 (mem_diffPsi3OpenDomain_iff.mp p.2).2.2.1)
          p.1.2.2.2.1) = ⊤ := by
  refine ⟨fun hle ↦ ?_, fun ⟨U, hU, hne, hrange⟩ ↦
    le_genericSubrank_of_isOpen_range_diffPsi3_eq_top hr hU hne hrange⟩
  obtain ⟨U, hU, ⟨p₀, hp₀⟩, hUrange⟩ :=
    (le_genericSubrank_iff_exists_isOpen_range_diffPsi_eq_top (by decide) r hr).mp hle
  let L := vec3DomEquiv K n r hr
  have hdom (q) (hq : q ∈ diffPsi3OpenDomain K n r hr) : L q ∈ diffPsiOpenDomain K n r hr :=
    mem_diffPsiOpenDomain_iff.mpr ⟨fun i ↦ by
      fin_cases i <;> [exact (mem_diffPsi3OpenDomain_iff.mp hq).1;
        exact (mem_diffPsi3OpenDomain_iff.mp hq).2.1;
        exact (mem_diffPsi3OpenDomain_iff.mp hq).2.2.1],
      (mem_diffPsi3OpenDomain_iff.mp hq).2.2.2⟩
  have hdom_inv (p) (hp : p ∈ diffPsiOpenDomain K n r hr) :
      L.symm p ∈ diffPsi3OpenDomain K n r hr :=
    mem_diffPsi3OpenDomain_iff.mpr ⟨(mem_diffPsiOpenDomain_iff.mp hp).1 0,
      (mem_diffPsiOpenDomain_iff.mp hp).1 1, (mem_diffPsiOpenDomain_iff.mp hp).1 2,
      (mem_diffPsiOpenDomain_iff.mp hp).2⟩
  let _ : TopologicalSpace ((∀ i : Fin 3, Matrix (Fin (n i)) (Fin (n i)) K) ×
    subrankTangentSubmodule K n r hr) := Module.zariskiTopology K _
  let _ : TopologicalSpace (Matrix (Fin (n 0)) (Fin (n 0)) K × Matrix (Fin (n 1)) (Fin (n 1)) K ×
    Matrix (Fin (n 2)) (Fin (n 2)) K × subrankTangentSubmodule K n r hr) :=
    Module.zariskiTopology K _
  have hU_ambient : IsOpen (Subtype.val '' U) :=
    (isOpen_zariski_diffPsiOpenDomain n r hr).isOpenMap_subtype_val U hU
  let U₃ : Set (diffPsi3OpenDomain K n r hr) := Subtype.val ⁻¹' (L ⁻¹' (Subtype.val '' U))
  refine ⟨U₃, (hU_ambient.preimage (LinearMap.continuous_zariski L.toLinearMap)).preimage
    continuous_subtype_val, ⟨⟨L.symm p₀.1, hdom_inv p₀.1 p₀.2⟩,
      ⟨p₀, hp₀, by change p₀.1 = L (L.symm p₀.1); exact (L.apply_symm_apply _).symm⟩⟩,
    fun q ⟨p, hpU, hpL⟩ ↦ ?_⟩
  have hp_eq : p = ⟨L q.1, hdom q.1 q.2⟩ := Subtype.ext hpL
  have hgl : vec3Fam (glOfIsUnitDet q.1.1 (mem_diffPsi3OpenDomain_iff.mp q.2).1)
      (glOfIsUnitDet q.1.2.1 (mem_diffPsi3OpenDomain_iff.mp q.2).2.1)
      (glOfIsUnitDet q.1.2.2.1 (mem_diffPsi3OpenDomain_iff.mp q.2).2.2.1) =
      fun i ↦ glOfIsUnitDet ((L q.1).1 i)
        ((mem_diffPsiOpenDomain_iff.mp (hdom q.1 q.2)).1 i) := by
    ext i : 1; apply Units.ext; fin_cases i <;> simp [L, vec3DomEquiv]
  rw [range_diffPsi3_eq_range_diffPsi, hgl]
  have h := hUrange p hpU; rw [hp_eq] at h; exact h

/-- Modewise matrix multiplication composes under `coordMatAction`. -/
theorem coordMatAction_mul {K ι : Type*} [CommSemiring K] [Fintype ι] {l m n : ι → ℕ}
    (A : ∀ i, Matrix (Fin (l i)) (Fin (m i)) K) (B : ∀ i, Matrix (Fin (m i)) (Fin (n i)) K)
    (T : (∀ i, Fin (n i)) → K) :
    coordMatAction A (coordMatAction B T) = coordMatAction (fun i ↦ A i * B i) T := by
  classical
  ext x; simp only [coordMatAction_apply, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  have hsum : (∑ y : ∀ i, Fin (m i), (∏ i, A i (x i) (y i)) * ((∏ i, B i (y i) (z i)) * T z)) =
      (∑ y : ∀ i, Fin (m i), ∏ i, A i (x i) (y i) * B i (y i) (z i)) * T z := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← mul_assoc, ← Finset.prod_mul_distrib]
  rw [hsum, ← Fintype.prod_sum (fun i b ↦ A i (x i) b * B i b (z i))]; rfl

/-- Equivariance identity $(d\psi_r)_{(g, T)}(A, S) = g \cdot (d\psi_r)_{(1, T)}(g^{-1} A, S)$. -/
theorem diffPsi_eq_glPiAction_diffPsi_one {K ι : Type*} [Field K] [Fintype ι]
    {n : ι → ℕ} {r : ℕ} (hr : ∀ i, r ≤ n i) (g : ∀ i, GL (Fin (n i)) K)
    (T : (∀ i, Fin (n i)) → K) (A : ∀ i, Matrix (Fin (n i)) (Fin (n i)) K)
    (S : subrankTangentSubmodule K n r hr) :
    diffPsi K n r hr g T (A, S) = glPiAction K g (diffPsi K n r hr 1 T
      (fun i ↦ (((g i)⁻¹ : GL (Fin (n i)) K) : Matrix (Fin (n i)) (Fin (n i)) K) * A i, S)) := by
  classical
  rw [diffPsi_apply, diffPsi_apply, map_add, map_sum, glPiAction_one, LinearEquiv.refl_apply]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← coordMatAction_gl, coordMatAction_mul]; congr 1; ext j a b
  by_cases hj : j = i
  · subst hj; simp only [Function.update_self]; rw [← Matrix.mul_assoc, Units.mul_inv (g j),
      Matrix.one_mul]
  · simp [hj]

/-- Equivariance of `range (diffPsi g T)`: equals `(range (diffPsi 1 T)).map (glPiAction K g)`. -/
theorem range_diffPsi_eq_map_glPiAction {K ι : Type*} [Field K] [Fintype ι]
    {n : ι → ℕ} {r : ℕ} (hr : ∀ i, r ≤ n i) (g : ∀ i, GL (Fin (n i)) K)
    (T : (∀ i, Fin (n i)) → K) :
    LinearMap.range (diffPsi K n r hr g T) =
      (LinearMap.range (diffPsi K n r hr 1 T)).map (glPiAction K g).toLinearMap := by
  refine le_antisymm ?_ (Submodule.map_le_iff_le_comap.mpr ?_)
  · rintro _ ⟨⟨A, S⟩, rfl⟩
    rw [diffPsi_eq_glPiAction_diffPsi_one hr g T A S]
    exact Submodule.mem_map_of_mem (LinearMap.mem_range_self _ _)
  · rintro _ ⟨⟨B, S⟩, rfl⟩
    refine ⟨(fun i ↦ (g i : Matrix (Fin (n i)) (Fin (n i)) K) * B i, S), ?_⟩
    change diffPsi K n r hr g T _ = glPiAction K g (diffPsi K n r hr 1 T (B, S))
    rw [diffPsi_eq_glPiAction_diffPsi_one]
    congr 2; refine Prod.ext (funext fun i ↦ ?_) rfl
    change (((g i)⁻¹ : GL (Fin (n i)) K) : Matrix _ _ K) * ((g i : Matrix _ _ K) * B i) = B i
    rw [← Matrix.mul_assoc, Units.inv_mul (g i), Matrix.one_mul]

@[simp] theorem range_diffPsi_eq_top_iff_one {K ι : Type*} [Field K] [Fintype ι]
    {n : ι → ℕ} {r : ℕ} (hr : ∀ i, r ≤ n i) (g : ∀ i, GL (Fin (n i)) K)
    (T : (∀ i, Fin (n i)) → K) :
    LinearMap.range (diffPsi K n r hr g T) = ⊤ ↔ LinearMap.range (diffPsi K n r hr 1 T) = ⊤ := by
  rw [range_diffPsi_eq_map_glPiAction]
  exact ⟨fun h ↦ Submodule.map_injective_of_injective (glPiAction K g).injective
      (by rw [h, Submodule.map_top, LinearEquiv.range]),
    fun h ↦ by rw [h, Submodule.map_top, LinearEquiv.range]⟩

/-- Three-tensor equivariance identity for `diffPsi3`. -/
theorem diffPsi3_eq_glPiAction_diffPsi3_one {K : Type*} [Field K] {n : Fin 3 → ℕ} {r : ℕ}
    (hr : ∀ i, r ≤ n i) (g₁ : GL (Fin (n 0)) K) (g₂ : GL (Fin (n 1)) K) (g₃ : GL (Fin (n 2)) K)
    (T : (∀ i : Fin 3, Fin (n i)) → K) (A : Matrix (Fin (n 0)) (Fin (n 0)) K)
    (B : Matrix (Fin (n 1)) (Fin (n 1)) K) (C : Matrix (Fin (n 2)) (Fin (n 2)) K)
    (S : subrankTangentSubmodule K n r hr) :
    diffPsi3 K n r hr g₁ g₂ g₃ T (A, B, C, S) = glPiAction K (vec3Fam g₁ g₂ g₃)
      (diffPsi3 K n r hr 1 1 1 T
        (((g₁⁻¹ : GL (Fin (n 0)) K) : Matrix (Fin (n 0)) (Fin (n 0)) K) * A,
          ((g₂⁻¹ : GL (Fin (n 1)) K) : Matrix (Fin (n 1)) (Fin (n 1)) K) * B,
          ((g₃⁻¹ : GL (Fin (n 2)) K) : Matrix (Fin (n 2)) (Fin (n 2)) K) * C, S)) := by
  rw [diffPsi3_eq_diffPsi, diffPsi3_eq_diffPsi, vec3Fam_one_eq_one,
    diffPsi_eq_glPiAction_diffPsi_one]
  refine congrArg (glPiAction K (vec3Fam g₁ g₂ g₃))
    (congrArg (diffPsi K n r hr 1 T) (Prod.ext (funext fun i ↦ ?_) rfl))
  fin_cases i <;> rfl

/-- Three-tensor equivariance of the image of `diffPsi3`. -/
theorem range_diffPsi3_eq_map_glPiAction {K : Type*} [Field K] {n : Fin 3 → ℕ} {r : ℕ}
    (hr : ∀ i, r ≤ n i) (g₁ : GL (Fin (n 0)) K) (g₂ : GL (Fin (n 1)) K) (g₃ : GL (Fin (n 2)) K)
    (T : (∀ i : Fin 3, Fin (n i)) → K) :
    LinearMap.range (diffPsi3 K n r hr g₁ g₂ g₃ T) =
      (LinearMap.range (diffPsi3 K n r hr 1 1 1 T)).map
        (glPiAction K (vec3Fam g₁ g₂ g₃)).toLinearMap := by
  rw [range_diffPsi3_eq_range_diffPsi, range_diffPsi3_eq_range_diffPsi, vec3Fam_one_eq_one,
    range_diffPsi_eq_map_glPiAction]

/-- Zariski openness in $Y_r$ of the locus where $(d\psi_r)_{(1, T)}$ is surjective. -/
theorem isOpen_zariski_range_diffPsi_one_eq_top {K ι : Type*} [Field K] [Fintype ι]
    (n : ι → ℕ) (r : ℕ) (hr : ∀ i, r ≤ n i) :
    @IsOpen (subrankTangentSubmodule K n r hr) (Module.zariskiTopology K _)
      {T | LinearMap.range (diffPsi K n r hr 1 T.1) = ⊤} := by
  classical
  let Y := subrankTangentSubmodule K n r hr
  let e := diffPsiDomEquiv K n r hr
  let x₀ : diffPsiCoordIndex n r → K := e (1, 0)
  let L : Y →ₗ[K] (diffPsiCoordIndex n r → K) :=
    e.toLinearMap.comp (LinearMap.inr K (∀ i, Matrix (Fin (n i)) (Fin (n i)) K) Y)
  have hpt (T : Y) : diffPsiCoordPoint K n r 1 T.1 = x₀ + L T := by
    ext k; rcases k with ⟨i, a, b⟩ | y <;> simp [diffPsiCoordPoint, x₀, L, e]
  have hiff (T : Y) : LinearMap.range (diffPsi K n r hr 1 T.1) = ⊤ ↔
      (TauCeti.jacobiMatrixAt (diffPsiPolyMap K n r) (x₀ + L T)).mulVec.Surjective := by
    rw [← hpt T, LinearMap.range_eq_top]; constructor <;> intro h U <;> obtain ⟨w, hw⟩ := h U
    · exact ⟨e w, (jacobiMatrixAt_diffPsiPolyMap_mulVec 1 T.2 w).trans hw⟩
    · refine ⟨e.symm w, ?_⟩
      rw [← jacobiMatrixAt_diffPsiPolyMap_mulVec 1 T.2, e.apply_symm_apply, hw]
  let _ : TopologicalSpace Y := Module.zariskiTopology K Y
  let _ : TopologicalSpace (diffPsiCoordIndex n r → K) := affineZariskiTopology K _
  let bY := Module.finBasis K Y
  let _ : TopologicalSpace (Fin (Module.finrank K Y) → K) := affineZariskiTopology K _
  have hshift_cont : Continuous (fun u : diffPsiCoordIndex n r → K ↦ x₀ + u) :=
    (show (fun u : diffPsiCoordIndex n r → K ↦ x₀ + u) =
        fun u k ↦ MvPolynomial.aeval u (MvPolynomial.C (x₀ k) + MvPolynomial.X k) from
      funext fun _ ↦ funext fun _ ↦ by simp) ▸ AlgebraicGeometry.continuous_affineZariski_poly _
  have hL_cont : Continuous L :=
    (show (L : Y → _) = (L.comp bY.equivFun.symm.toLinearMap) ∘ bY.equivFun from
      funext fun _ ↦ by simp) ▸
      (LinearMap.continuous_affineZariski _).comp
        (Module.isHomeomorph_zariski_of_linearEquiv bY.equivFun).continuous
  have heq : {T : Y | LinearMap.range (diffPsi K n r hr 1 T.1) = ⊤} = ((fun u ↦ x₀ + u) ∘ L) ⁻¹'
      {v | (TauCeti.jacobiMatrixAt (diffPsiPolyMap K n r) v).mulVec.Surjective} := by
    ext T; simp [hiff]
  exact heq ▸ (isOpen_affineZariski_mulVec_surjective_jacobiMatrixAt _).preimage
    (hshift_cont.comp hL_cont)

/-- Over an infinite field, surjectivity of `diffPsi K n r hr 1 T` at `T ∈ X_r` implies
`r ≤ genericSubrank K n`. -/
theorem le_genericSubrank_of_range_diffPsi_one_eq_top {K ι : Type*} [Field K] [Infinite K]
    [Fintype ι] (hι : 2 ≤ Fintype.card ι) {n : ι → ℕ} {r : ℕ} (hr : ∀ i, r ≤ n i)
    {T : (∀ i, Fin (n i)) → K} (hT : T ∈ subrankSupportSpace K n r hr)
    (hrange : LinearMap.range (diffPsi K n r hr 1 T) = ⊤) : r ≤ genericSubrank K n :=
  le_genericSubrank_of_range_diffPsi_eq_top hι hr 1 hT hrange

/-- Over an infinite field, surjectivity of `diffPsi K n r hr 1 T` on a nonempty Zariski-open
subset of `subrankSupportOpenSet K n r hr` implies `r ≤ genericSubrank K n`. -/
theorem le_genericSubrank_of_isOpen_range_diffPsi_one_eq_top {K ι : Type*} [Field K] [Infinite K]
    [Fintype ι] (hι : 2 ≤ Fintype.card ι) {n : ι → ℕ} {r : ℕ} (hr : ∀ i, r ≤ n i)
    {U : Set (subrankSupportOpenSet K n r hr)}
    (_hU : @IsOpen _ (@instTopologicalSpaceSubtype _ _ (Module.zariskiTopology K _)) U)
    (hne : U.Nonempty) (hrange : ∀ T ∈ U, LinearMap.range (diffPsi K n r hr 1 T.1.1) = ⊤) :
    r ≤ genericSubrank K n :=
  let ⟨T, hT⟩ := hne
  le_genericSubrank_of_range_diffPsi_one_eq_top hι hr
    (mem_subrankSupportOpenSet_iff.mp T.2) (hrange T hT)

/-- Over a field of characteristic zero, `r ≤ genericSubrank K n` holds iff `diffPsi K n r hr 1`
is surjective on a nonempty Zariski-open subset of `subrankSupportOpenSet K n r hr`. -/
theorem le_genericSubrank_iff_exists_isOpen_range_diffPsi_one_eq_top {K ι : Type*} [Field K]
    [CharZero K] [Fintype ι] (hι : 2 ≤ Fintype.card ι) {n : ι → ℕ} (r : ℕ) (hr : ∀ i, r ≤ n i) :
    r ≤ genericSubrank K n ↔
      ∃ U : Set (subrankSupportOpenSet K n r hr),
        @IsOpen _ (@instTopologicalSpaceSubtype _ _ (Module.zariskiTopology K _)) U ∧
        U.Nonempty ∧ ∀ T ∈ U, LinearMap.range (diffPsi K n r hr 1 T.1.1) = ⊤ := by
  refine ⟨fun hle ↦ ?_, fun ⟨U, hU, hne, hrange⟩ ↦
    le_genericSubrank_of_isOpen_range_diffPsi_one_eq_top hι hr hU hne hrange⟩
  obtain ⟨W, _, ⟨p₀, hp₀⟩, hWrange⟩ :=
    (le_genericSubrank_iff_exists_isOpen_range_diffPsi_eq_top hι r hr).mp hle
  let _ : TopologicalSpace (subrankTangentSubmodule K n r hr) := Module.zariskiTopology K _
  refine ⟨{T | LinearMap.range (diffPsi K n r hr 1 T.1.1) = ⊤},
    (isOpen_zariski_range_diffPsi_one_eq_top n r hr).preimage continuous_subtype_val,
    ⟨⟨p₀.1.2, mem_subrankSupportOpenSet_iff.mpr (mem_diffPsiOpenDomain_iff.mp p₀.2).2⟩,
      (range_diffPsi_eq_top_iff_one hr _ _).mp (hWrange p₀ hp₀)⟩, fun _ h ↦ h⟩

/-- Three-tensor specialization of `le_genericSubrank_of_range_diffPsi_one_eq_top`. -/
theorem le_genericSubrank_of_range_diffPsi3_one_eq_top {K : Type*} [Field K] [Infinite K]
    {n : Fin 3 → ℕ} {r : ℕ} (hr : ∀ i, r ≤ n i) {T : (∀ i : Fin 3, Fin (n i)) → K}
    (hT : T ∈ subrankSupportSpace K n r hr)
    (hrange : LinearMap.range (diffPsi3 K n r hr 1 1 1 T) = ⊤) : r ≤ genericSubrank K n :=
  le_genericSubrank_of_range_diffPsi3_eq_top hr 1 1 1 hT hrange

/-- Three-tensor generic full-rank differential lower bound at `(1, 1, 1, T)`. -/
theorem le_genericSubrank_of_isOpen_range_diffPsi3_one_eq_top {K : Type*} [Field K] [Infinite K]
    {n : Fin 3 → ℕ} {r : ℕ} (hr : ∀ i, r ≤ n i) {U : Set (subrankSupportOpenSet K n r hr)}
    (_hU : @IsOpen _ (@instTopologicalSpaceSubtype _ _ (Module.zariskiTopology K _)) U)
    (hne : U.Nonempty) (hrange : ∀ T ∈ U, LinearMap.range (diffPsi3 K n r hr 1 1 1 T.1.1) = ⊤) :
    r ≤ genericSubrank K n :=
  let ⟨T, hT⟩ := hne
  le_genericSubrank_of_range_diffPsi3_one_eq_top hr
    (mem_subrankSupportOpenSet_iff.mp T.2) (hrange T hT)

/-- Three-tensor characteristic-zero equivalence between `r ≤ genericSubrank K n` and generic
surjectivity of `diffPsi3 K n r hr 1 1 1 T` on $X_r$. -/
theorem le_genericSubrank_iff_exists_isOpen_range_diffPsi3_one_eq_top {K : Type*} [Field K]
    [CharZero K] {n : Fin 3 → ℕ} (r : ℕ) (hr : ∀ i, r ≤ n i) :
    r ≤ genericSubrank K n ↔
      ∃ U : Set (subrankSupportOpenSet K n r hr),
        @IsOpen _ (@instTopologicalSpaceSubtype _ _ (Module.zariskiTopology K _)) U ∧
        U.Nonempty ∧ ∀ T ∈ U, LinearMap.range (diffPsi3 K n r hr 1 1 1 T.1.1) = ⊤ := by
  simp_rw [range_diffPsi3_eq_range_diffPsi, vec3Fam_one_eq_one]
  exact le_genericSubrank_iff_exists_isOpen_range_diffPsi_one_eq_top (by decide) r hr

/-! ### Slice decomposition and top-left $r \times r$ reduction of $\mathrm{im}(d)$ -/

@[simp] theorem diffPsi_one_zero_left {K ι : Type*} [Field K] [Fintype ι] {n : ι → ℕ} {r : ℕ}
    {hr : ∀ i, r ≤ n i} (T : (∀ i, Fin (n i)) → K) (S : subrankTangentSubmodule K n r hr) :
    diffPsi K n r hr 1 T (0, S) = S.1 := by
  classical
  have hzero (i : ι) : coordMatAction
      (Function.update (fun j ↦ (1 : Matrix (Fin (n j)) (Fin (n j)) K)) i 0) T = 0 := by
    ext x; rw [coordMatAction_apply]; refine Finset.sum_eq_zero fun y _ ↦ ?_
    rw [prod_update_erase]; simp
  simp [diffPsi_apply, hzero]

theorem diffPsi3_one_zero_S {K : Type*} [Field K] {n : Fin 3 → ℕ} {r : ℕ}
    {hr : ∀ i, r ≤ n i} (T : (∀ i : Fin 3, Fin (n i)) → K)
    (S : subrankTangentSubmodule K n r hr) : diffPsi3 K n r hr 1 1 1 T (0, 0, 0, S) = S.1 := by
  rw [diffPsi3_eq_diffPsi, vec3Fam_one_eq_one]
  have h0 : vec3Fam (α := fun i ↦ Matrix (Fin (n i)) (Fin (n i)) K) 0 0 0 = 0 := by
    ext i; fin_cases i <;> rfl
  rw [h0, diffPsi_one_zero_left]

/-- Image of `(0, 0, 0, Y_r)` under `diffPsi3 K n r hr 1 1 1 T` equals $Y_r$. -/
theorem range_diffPsi3_one_inr {K : Type*} [Field K] (n : Fin 3 → ℕ) (r : ℕ) (hr : ∀ i, r ≤ n i)
    (T : (∀ i : Fin 3, Fin (n i)) → K) :
    LinearMap.range ((diffPsi3 K n r hr 1 1 1 T).comp
      ((LinearMap.inr K _ _).comp ((LinearMap.inr K _ _).comp (LinearMap.inr K _ _)))) =
      subrankTangentSubmodule K n r hr := by
  ext U; simp only [LinearMap.mem_range, LinearMap.comp_apply, LinearMap.inr_apply,
    diffPsi3_one_zero_S]
  exact ⟨fun ⟨S, hS⟩ ↦ hS ▸ S.2, fun hU ↦ ⟨⟨U, hU⟩, rfl⟩⟩

theorem image_diffPsi3_one_subrankTangentSubmodule {K : Type*} [Field K] (n : Fin 3 → ℕ) (r : ℕ)
    (hr : ∀ i, r ≤ n i) (T : (∀ i : Fin 3, Fin (n i)) → K) :
    diffPsi3 K n r hr 1 1 1 T '' {p | p.1 = 0 ∧ p.2.1 = 0 ∧ p.2.2.1 = 0} =
      (subrankTangentSubmodule K n r hr : Set ((∀ i : Fin 3, Fin (n i)) → K)) := by
  ext U; constructor
  · rintro ⟨⟨_, _, _, S⟩, ⟨rfl, rfl, rfl⟩, rfl⟩; rw [diffPsi3_one_zero_S]; exact S.2
  · intro hU; exact ⟨(0, 0, 0, ⟨U, hU⟩), ⟨rfl, rfl, rfl⟩, diffPsi3_one_zero_S T ⟨U, hU⟩⟩

/-- First-mode matrix slice $L_i = [T_{i j k}]_{j, k}$ of a $3$-tensor $T$. -/
def sliceMat1 {K : Type*} {n : Fin 3 → ℕ} (T : (∀ i : Fin 3, Fin (n i)) → K) (i : Fin (n 0)) :
    Matrix (Fin (n 1)) (Fin (n 2)) K := Matrix.of fun j k ↦ T (vec3Dep i j k)
/-- Second-mode matrix slice $M_j = [T_{i j k}]_{i, k}$ of a $3$-tensor $T$. -/
def sliceMat2 {K : Type*} {n : Fin 3 → ℕ} (T : (∀ i : Fin 3, Fin (n i)) → K) (j : Fin (n 1)) :
    Matrix (Fin (n 0)) (Fin (n 2)) K := Matrix.of fun i k ↦ T (vec3Dep i j k)
/-- Third-mode matrix slice $N_k = [T_{i j k}]_{i, j}$ of a $3$-tensor $T$. -/
def sliceMat3 {K : Type*} {n : Fin 3 → ℕ} (T : (∀ i : Fin 3, Fin (n i)) → K) (k : Fin (n 2)) :
    Matrix (Fin (n 0)) (Fin (n 1)) K := Matrix.of fun i j ↦ T (vec3Dep i j k)
@[simp, grind =] theorem sliceMat1_apply {K : Type*} {n : Fin 3 → ℕ}
    (T : (∀ i : Fin 3, Fin (n i)) → K) (i : Fin (n 0)) (j : Fin (n 1)) (k : Fin (n 2)) :
    sliceMat1 T i j k = T (vec3Dep i j k) := by rfl
@[simp, grind =] theorem sliceMat2_apply {K : Type*} {n : Fin 3 → ℕ}
    (T : (∀ i : Fin 3, Fin (n i)) → K) (j : Fin (n 1)) (i : Fin (n 0)) (k : Fin (n 2)) :
    sliceMat2 T j i k = T (vec3Dep i j k) := by rfl
@[simp, grind =] theorem sliceMat3_apply {K : Type*} {n : Fin 3 → ℕ}
    (T : (∀ i : Fin 3, Fin (n i)) → K) (k : Fin (n 2)) (i : Fin (n 0)) (j : Fin (n 1)) :
    sliceMat3 T k i j = T (vec3Dep i j k) := by rfl

/-- Span $\mathcal{L}$ of the first-mode slices $L_i$ of $T$. -/
def sliceSpan1 {K : Type*} [CommSemiring K] {n : Fin 3 → ℕ}
    (T : (∀ i : Fin 3, Fin (n i)) → K) : Submodule K (Matrix (Fin (n 1)) (Fin (n 2)) K) :=
  Submodule.span K (Set.range (sliceMat1 T))
/-- Span $\mathcal{M}$ of the second-mode slices $M_j$ of $T$. -/
def sliceSpan2 {K : Type*} [CommSemiring K] {n : Fin 3 → ℕ}
    (T : (∀ i : Fin 3, Fin (n i)) → K) : Submodule K (Matrix (Fin (n 0)) (Fin (n 2)) K) :=
  Submodule.span K (Set.range (sliceMat2 T))
/-- Span $\mathcal{N}$ of the third-mode slices $N_k$ of $T$. -/
def sliceSpan3 {K : Type*} [CommSemiring K] {n : Fin 3 → ℕ}
    (T : (∀ i : Fin 3, Fin (n i)) → K) : Submodule K (Matrix (Fin (n 0)) (Fin (n 1)) K) :=
  Submodule.span K (Set.range (sliceMat3 T))
theorem sliceSpan1_def {K : Type*} [CommSemiring K] {n : Fin 3 → ℕ}
    (T : (∀ i : Fin 3, Fin (n i)) → K) :
    sliceSpan1 T = Submodule.span K (Set.range (sliceMat1 T)) := by rfl
theorem sliceSpan2_def {K : Type*} [CommSemiring K] {n : Fin 3 → ℕ}
    (T : (∀ i : Fin 3, Fin (n i)) → K) :
    sliceSpan2 T = Submodule.span K (Set.range (sliceMat2 T)) := by rfl
theorem sliceSpan3_def {K : Type*} [CommSemiring K] {n : Fin 3 → ℕ}
    (T : (∀ i : Fin 3, Fin (n i)) → K) :
    sliceSpan3 T = Submodule.span K (Set.range (sliceMat3 T)) := by rfl

/-- Coordinate slice of a general order-`ι` tensor `T` along mode `i` at index `a`. -/
noncomputable def coordSlice {K ι : Type*} {n : ι → ℕ} (T : (∀ j, Fin (n j)) → K) (i : ι)
    (a : Fin (n i)) : coordHatSpace K n i :=
  let _ : DecidableEq ι := Classical.decEq ι
  fun y ↦ T (Function.subtypeNeLift i y a)

/-- Span of the coordinate slices of `T` along mode `i`. -/
noncomputable def coordSliceSpan {K ι : Type*} [CommSemiring K] {n : ι → ℕ}
    (T : (∀ j, Fin (n j)) → K) (i : ι) : Submodule K (coordHatSpace K n i) :=
  Submodule.span K (Set.range (coordSlice T i))

theorem coordSlice_apply {K ι : Type*} [DecidableEq ι] {n : ι → ℕ} (T : (∀ j, Fin (n j)) → K)
    (i : ι) (a : Fin (n i)) (y : ∀ j : ({i}ᶜ : Set ι), Fin (n j)) :
    coordSlice T i a y = T (Function.subtypeNeLift i y a) := by
  dsimp [coordSlice]; rw [subtypeNeLift_congr (Classical.decEq ι) _]

theorem coordSliceSpan_def {K ι : Type*} [CommSemiring K] {n : ι → ℕ}
    (T : (∀ j, Fin (n j)) → K) (i : ι) :
    coordSliceSpan T i = Submodule.span K (Set.range (coordSlice T i)) := by rfl

private lemma coordMatAction_update_one_apply {K ι : Type*} [CommSemiring K] [Fintype ι]
    [DecidableEq ι] {n : ι → ℕ} (i : ι) (B : Matrix (Fin (n i)) (Fin (n i)) K)
    (T : (∀ j, Fin (n j)) → K) (x : ∀ j, Fin (n j)) :
    coordMatAction (Function.update (1 : ∀ j, Matrix (Fin (n j)) (Fin (n j)) K) i B) T x =
      ∑ t : Fin (n i), B (x i) t * T (Function.update x i t) := by
  rw [coordMatAction_apply]
  let e : Fin (n i) × (∀ j : ({i}ᶜ : Set ι), Fin (n j)) ≃ (∀ j, Fin (n j)) :=
    { toFun := fun p ↦ Function.subtypeNeLift i p.2 p.1
      invFun := fun y ↦ (y i, fun j ↦ y j.1)
      left_inv := fun ⟨a, z⟩ ↦ Prod.ext (by simp [Function.subtypeNeLift_compl_self])
        (funext fun j ↦ by simp [Function.subtypeNeLift_compl_of_ne _ _ _ _ j.2])
      right_inv := fun y ↦ by simp [Function.subtypeNeLift_restriction_eq_update] }
  rw [← Fintype.sum_equiv e _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ ↦ (Finset.sum_eq_single (fun j : ({i}ᶜ : Set ι) ↦ x j.1)
    (fun z _ hz ↦ ?_) (fun h ↦ (h (Finset.mem_univ _)).elim)).trans ?_
  · obtain ⟨j, hj⟩ : ∃ j : ({i}ᶜ : Set ι), z j ≠ x j.1 := by
      by_contra hall; push Not at hall; exact hz (funext hall)
    have h0 : Function.update (1 : ∀ k, Matrix (Fin (n k)) (Fin (n k)) K) i B j.1
        (x j.1) (e (t, z) j.1) = 0 := by
      rw [Function.update_of_ne j.2]
      have hej : e (t, z) j.1 = z j := @Function.subtypeNeLift_coe ι _ (fun k ↦ Fin (n k)) i z t j
      rw [hej]; change (1 : Matrix (Fin (n j.1)) (Fin (n j.1)) K) (x j.1) (z j) = 0
      simp only [Matrix.one_apply, ite_eq_right_iff]; exact fun h ↦ (hj h.symm).elim
    rw [Finset.prod_eq_zero (Finset.mem_univ j.1) h0, zero_mul]
  · have hprod : (∏ j : ι, Function.update (1 : ∀ k, Matrix (Fin (n k)) (Fin (n k)) K) i B j
        (x j) (e (t, fun j ↦ x j.1) j)) = B (x i) t := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        Finset.prod_eq_one (fun j hj ↦ by
          have hne := Finset.ne_of_mem_erase hj
          simp [e, hne, Function.subtypeNeLift_compl_of_ne _ _ _ _ hne]), mul_one]
      simp [e, Function.subtypeNeLift_compl_self]
    rw [hprod, show e (t, fun j ↦ x j.1) = Function.update x i t from
      Function.subtypeNeLift_restriction_eq_update i x t]

/-- Image of the `i`-th matrix factor under `diffPsi K n r hr 1 T` equals
`coordSlotSubmodule n i (coordSliceSpan T i)`. -/
theorem range_diffPsi_one_singleSlot {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    {n : ι → ℕ} {r : ℕ} (hr : ∀ i, r ≤ n i) (T : (∀ j, Fin (n j)) → K) (i : ι) :
    Set.range (fun B : Matrix (Fin (n i)) (Fin (n i)) K ↦
      diffPsi K n r hr 1 T
        (Function.update (0 : ∀ j, Matrix (Fin (n j)) (Fin (n j)) K) i B, 0)) =
      (coordSlotSubmodule n i (coordSliceSpan T i) : Set ((∀ j, Fin (n j)) → K)) := by
  have heval (B : Matrix (Fin (n i)) (Fin (n i)) K) :
      diffPsi K n r hr 1 T
        (Function.update (0 : ∀ j, Matrix (Fin (n j)) (Fin (n j)) K) i B, 0) =
        coordMatAction (Function.update (1 : ∀ j, Matrix (Fin (n j)) (Fin (n j)) K) i B) T := by
    rw [diffPsi_apply, Submodule.coe_zero, map_zero, add_zero, Finset.sum_eq_single i]
    · congr 1; ext j; by_cases hj : j = i <;> [subst hj; skip] <;> simp [*]
    · intro k _ hki; ext x; rw [coordMatAction_apply]; refine Finset.sum_eq_zero fun y _ ↦ ?_
      rw [prod_update_erase]; simp [hki]
    · exact fun h ↦ (h (Finset.mem_univ _)).elim
  ext U; simp only [Set.mem_range, heval, SetLike.mem_coe,
    mem_coordSlotSubmodule_iff_subtypeNeLift, coordSliceSpan_def,
    Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨B, rfl⟩ a
    refine ⟨fun t ↦ B a t, funext fun z ↦ ?_⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, coordSlice_apply,
      coordMatAction_update_one_apply, Function.subtypeNeLift_compl_self]
    refine Finset.sum_congr rfl fun t _ ↦ congrArg (B a t * T ·) (funext fun j ↦ ?_)
    by_cases hj : j = i <;> [subst hj; skip] <;> simp [*, Function.subtypeNeLift_compl_self,
      Function.subtypeNeLift_compl_of_ne]
  · intro hU; choose c hc using hU
    refine ⟨Matrix.of fun a t ↦ c a t, funext fun x ↦ ?_⟩
    rw [coordMatAction_update_one_apply]
    have hx := congrFun (hc (x i)) (fun j : ({i}ᶜ : Set ι) ↦ x j.1)
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, coordSlice_apply,
      Function.subtypeNeLift_restriction_eq_update] using hx

private lemma map_sliceSpan_eq {K : Type*} [CommSemiring K] {n : Fin 3 → ℕ} {M : Type*}
    [AddCommMonoid M] [Module K M] {idx : Fin 3} (e : M ≃ₗ[K] coordHatSpace K n idx)
    (T : (∀ i : Fin 3, Fin (n i)) → K) (f : Fin (n idx) → M)
    (hf : ∀ a y, e (f a) y = T (Function.subtypeNeLift idx y a)) :
    (Submodule.span K (Set.range f)).map e.toLinearMap = coordSliceSpan T idx := by
  rw [coordSliceSpan_def, Submodule.map_span, ← Set.range_comp]
  exact congrArg (Submodule.span K) (congrArg Set.range (funext fun a ↦ funext fun y ↦
    (hf a y).trans (coordSlice_apply T idx a y).symm))

private lemma range_diffPsi3_one_slot_aux {K : Type*} [Field K] (n : Fin 3 → ℕ) (r : ℕ)
    (hr : ∀ i, r ≤ n i) (T : (∀ i : Fin 3, Fin (n i)) → K) (idx : Fin 3)
    (inj : Matrix (Fin (n idx)) (Fin (n idx)) K →ₗ[K] (Matrix (Fin (n 0)) (Fin (n 0)) K ×
      Matrix (Fin (n 1)) (Fin (n 1)) K × Matrix (Fin (n 2)) (Fin (n 2)) K ×
      subrankTangentSubmodule K n r hr))
    (hinj : ∀ B, vec3DomEquiv K n r hr (inj B) =
      (Function.update (0 : ∀ j : Fin 3, Matrix (Fin (n j)) (Fin (n j)) K) idx B, 0)) :
    LinearMap.range ((diffPsi3 K n r hr 1 1 1 T).comp inj) =
      coordSlotSubmodule n idx (coordSliceSpan T idx) := by
  ext U; rw [LinearMap.mem_range, ← SetLike.mem_coe, ← range_diffPsi_one_singleSlot hr T idx,
    Set.mem_range]
  refine exists_congr fun B ↦ ?_
  have hL : diffPsi3 K n r hr 1 1 1 T (inj B) =
      diffPsi K n r hr 1 T (vec3DomEquiv K n r hr (inj B)) := by
    rw [← vec3Fam_one_eq_one]; exact diffPsi3_toFun_eq 1 1 1 T (inj B)
  rw [LinearMap.comp_apply, hL, hinj B]

/-- Image of `(Mat_{n_1, n_1}, 0, 0, 0)` under `diffPsi3 K n r hr 1 1 1 T` equals
`matSlotSubmodule1 n (sliceSpan1 T)`. -/
theorem range_diffPsi3_one_slot1 {K : Type*} [Field K] (n : Fin 3 → ℕ) (r : ℕ)
    (hr : ∀ i, r ≤ n i) (T : (∀ i : Fin 3, Fin (n i)) → K) :
    LinearMap.range ((diffPsi3 K n r hr 1 1 1 T).comp (LinearMap.inl K _ _)) =
      matSlotSubmodule1 n (sliceSpan1 T) := by
  rw [matSlotSubmodule1_eq_coordSlotSubmodule, sliceSpan1_def, map_sliceSpan_eq
    (matEquivCoordHat1 K n) T _ (fun a y ↦ by
      rw [matEquivCoordHat1_apply, sliceMat1_apply]; refine congrArg T (funext fun s ↦ ?_)
      fin_cases s <;>
        simp [Function.subtypeNeLift_compl_self, Function.subtypeNeLift_compl_of_ne])]
  exact range_diffPsi3_one_slot_aux n r hr T 0 _ fun B ↦
    Prod.ext (funext fun i ↦ by fin_cases i <;> rfl) rfl

/-- Image of `(0, Mat_{n_2, n_2}, 0, 0)` under `diffPsi3 K n r hr 1 1 1 T` equals
`matSlotSubmodule2 n (sliceSpan2 T)`. -/
theorem range_diffPsi3_one_slot2 {K : Type*} [Field K] (n : Fin 3 → ℕ) (r : ℕ)
    (hr : ∀ i, r ≤ n i) (T : (∀ i : Fin 3, Fin (n i)) → K) :
    LinearMap.range ((diffPsi3 K n r hr 1 1 1 T).comp
      ((LinearMap.inr K _ _).comp (LinearMap.inl K _ _))) =
      matSlotSubmodule2 n (sliceSpan2 T) := by
  rw [matSlotSubmodule2_eq_coordSlotSubmodule, sliceSpan2_def, map_sliceSpan_eq
    (matEquivCoordHat2 K n) T _ (fun b y ↦ by
      rw [matEquivCoordHat2_apply, sliceMat2_apply]; refine congrArg T (funext fun s ↦ ?_)
      fin_cases s <;>
        simp [Function.subtypeNeLift_compl_self, Function.subtypeNeLift_compl_of_ne])]
  exact range_diffPsi3_one_slot_aux n r hr T 1 _ fun B ↦
    Prod.ext (funext fun i ↦ by fin_cases i <;> rfl) rfl

/-- Image of `(0, 0, Mat_{n_3, n_3}, 0)` under `diffPsi3 K n r hr 1 1 1 T` equals
`matSlotSubmodule3 n (sliceSpan3 T)`. -/
theorem range_diffPsi3_one_slot3 {K : Type*} [Field K] (n : Fin 3 → ℕ) (r : ℕ)
    (hr : ∀ i, r ≤ n i) (T : (∀ i : Fin 3, Fin (n i)) → K) :
    LinearMap.range ((diffPsi3 K n r hr 1 1 1 T).comp
      ((LinearMap.inr K _ _).comp ((LinearMap.inr K _ _).comp (LinearMap.inl K _ _)))) =
      matSlotSubmodule3 n (sliceSpan3 T) := by
  rw [matSlotSubmodule3_eq_coordSlotSubmodule, sliceSpan3_def, map_sliceSpan_eq
    (matEquivCoordHat3 K n) T _ (fun c y ↦ by
      rw [matEquivCoordHat3_apply, sliceMat3_apply]; refine congrArg T (funext fun s ↦ ?_)
      fin_cases s <;>
        simp [Function.subtypeNeLift_compl_self, Function.subtypeNeLift_compl_of_ne])]
  exact range_diffPsi3_one_slot_aux n r hr T 2 _ fun C ↦
    Prod.ext (funext fun i ↦ by fin_cases i <;> rfl) rfl

/-- General-order slice decomposition of $\mathrm{im}((d\psi_r)_{(1, T)})$. -/
theorem range_diffPsi_one_eq_sup {K ι : Type*} [Field K] [Fintype ι]
    (n : ι → ℕ) (r : ℕ) (hr : ∀ i, r ≤ n i) (T : (∀ j, Fin (n j)) → K) :
    LinearMap.range (diffPsi K n r hr 1 T) =
      (⨆ i : ι, coordSlotSubmodule n i (coordSliceSpan T i)) ⊔
        subrankTangentSubmodule K n r hr := by
  classical
  refine le_antisymm ?_ (sup_le (iSup_le fun i U hU ↦ ?_) fun S hS ↦
    ⟨(0, ⟨S, hS⟩), diffPsi_one_zero_left T ⟨S, hS⟩⟩)
  · rintro _ ⟨⟨A, S⟩, rfl⟩
    let inlA := LinearMap.inl K (∀ j, Matrix (Fin (n j)) (Fin (n j)) K)
      (subrankTangentSubmodule K n r hr)
    have hA : A = ∑ i : ι,
        Function.update (0 : ∀ k, Matrix (Fin (n k)) (Fin (n k)) K) i (A i) := by
      ext j; rw [Finset.sum_apply, Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [Function.update_of_ne hij.symm]
      · exact fun h ↦ (h (Finset.mem_univ _)).elim
    have hsplit : (A, S) = inlA A + (0, S) := Prod.ext (add_zero A).symm (zero_add S).symm
    rw [hsplit, map_add, diffPsi_one_zero_left]
    change (diffPsi K n r hr 1 T).comp inlA A + S.1 ∈ _
    rw [hA, map_sum]
    refine Submodule.add_mem_sup (sum_mem fun i _ ↦ Submodule.mem_iSup_of_mem i ?_) S.2
    rw [← SetLike.mem_coe, ← range_diffPsi_one_singleSlot hr T i]; exact ⟨A i, rfl⟩
  · rw [← SetLike.mem_coe, ← range_diffPsi_one_singleSlot hr T i] at hU
    obtain ⟨B, rfl⟩ := hU
    exact ⟨(Function.update (0 : ∀ j, Matrix (Fin (n j)) (Fin (n j)) K) i B, 0), rfl⟩

/-- Slice decomposition $\mathrm{im}(d) = \mathcal{L}[1] + \mathcal{M}[2] + \mathcal{N}[3] + Y_r$
for $3$-tensors. -/
theorem range_diffPsi3_one_eq_sup {K : Type*} [Field K] (n : Fin 3 → ℕ) (r : ℕ)
    (hr : ∀ i, r ≤ n i) (T : (∀ i : Fin 3, Fin (n i)) → K) :
    LinearMap.range (diffPsi3 K n r hr 1 1 1 T) =
      matSlotSubmodule1 n (sliceSpan1 T) ⊔ matSlotSubmodule2 n (sliceSpan2 T) ⊔
        matSlotSubmodule3 n (sliceSpan3 T) ⊔ subrankTangentSubmodule K n r hr := by
  refine le_antisymm ?_ (sup_le (sup_le (sup_le ?_ ?_) ?_) fun U hU ↦
    ⟨(0, 0, 0, ⟨U, hU⟩), diffPsi3_one_zero_S T ⟨U, hU⟩⟩)
  · rintro _ ⟨⟨A, B, C, S⟩, rfl⟩
    have hsplit : (A, B, C, S) = (A, 0, 0, 0) + (0, B, 0, 0) + (0, 0, C, 0) + (0, 0, 0, S) := by
      simp
    rw [hsplit, map_add, map_add, map_add]
    exact Submodule.add_mem_sup (Submodule.add_mem_sup (Submodule.add_mem_sup
      (by rw [← range_diffPsi3_one_slot1 n r hr T]; exact ⟨A, rfl⟩)
      (by rw [← range_diffPsi3_one_slot2 n r hr T]; exact ⟨B, rfl⟩))
      (by rw [← range_diffPsi3_one_slot3 n r hr T]; exact ⟨C, rfl⟩))
      (by rw [diffPsi3_one_zero_S]; exact S.2)
  · rw [← range_diffPsi3_one_slot1 n r hr T]; rintro _ ⟨A, rfl⟩; exact ⟨(A, 0, 0, 0), rfl⟩
  · rw [← range_diffPsi3_one_slot2 n r hr T]; rintro _ ⟨B, rfl⟩; exact ⟨(0, B, 0, 0), rfl⟩
  · rw [← range_diffPsi3_one_slot3 n r hr T]; rintro _ ⟨C, rfl⟩; exact ⟨(0, 0, C, 0), rfl⟩

end Papers.arxiv_2205_15168
