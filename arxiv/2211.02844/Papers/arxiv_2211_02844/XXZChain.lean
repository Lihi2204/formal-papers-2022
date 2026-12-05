module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gunter M. Schütz, "A reverse duality for
   the ASEP with open boundaries", arXiv:2211.02844 (v1), https://arxiv.org/abs/2211.02844, DOI:
   https://doi.org/10.1088/1751-8121/acda6a. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_02844.BoundaryParams
public import Papers.arxiv_2211_02844.Operators

/-!
# XXZ Quantum Spin-Chain Representation of the Open ASEP Generator (Appendix A)

Pauli spin matrices $\sigma^x, \sigma^y, \sigma^z, \sigma^\pm$ and occupation/vacancy projectors,
exact Pauli expansion of the complexified open ASEP quantum Hamiltonian $H = -W^{\mathsf{T}}$,
the symmetrizing diagonal similarity matrix $\hat{Q} = \prod_{k=L_-}^{L_+} q^{k \hat{n}_k}$, the
similarity transformation $\hat{Q}^{-1} H \hat{Q} = H^{\mathrm{XXZ}}$ to the open XXZ chain with
non-diagonal and non-Hermitian boundary fields (`arXiv:2211.02844v1`, Appendix A), and a Lean
counterexample witnessing the upper product limit $L_+ - 1$ in the definition of $\hat{Q}$.

## Main declarations

- **Pauli matrices and algebra**: `Papers.arxiv_2211_02844.pauliX`,
  `Papers.arxiv_2211_02844.pauliY`, `Papers.arxiv_2211_02844.pauliZ`,
  `Papers.arxiv_2211_02844.pauliPlus`, `Papers.arxiv_2211_02844.pauliMinus`,
  `Papers.arxiv_2211_02844.pauliPlus_eq`, `Papers.arxiv_2211_02844.pauliMinus_eq`,
  `Papers.arxiv_2211_02844.numOp_eq_one_sub_pauliZ`,
  `Papers.arxiv_2211_02844.vacOp_eq_one_add_pauliZ`.
- **Complexified ASEP Hamiltonian and Pauli form**: `Papers.arxiv_2211_02844.asepHamiltonianC`,
  `Papers.arxiv_2211_02844.asepHamiltonianC_eq_pauli`.
- **Symmetrizing similarity transformation and XXZ Hamiltonian**:
  `Papers.arxiv_2211_02844.xxzTransform`,
  `Papers.arxiv_2211_02844.xxzTransform_eq_prod_localOp`,
  `Papers.arxiv_2211_02844.xxzTransform_mul_inv`, `Papers.arxiv_2211_02844.xxzE0`,
  `Papers.arxiv_2211_02844.xxzHamiltonian`,
  `Papers.arxiv_2211_02844.inv_xxzTransform_mul_asepHamiltonianC_mul_xxzTransform`.
- **Appendix A upper product limit witness**: `Papers.arxiv_2211_02844.xxzTransformTrunc`,
  `Papers.arxiv_2211_02844.erratum_xxzTransform_limit_counterexample`.

## Source correspondence

`main.tex`:
- `\label{Def:localmatrices}` (ll. 2480–2499): `Papers.arxiv_2211_02844.pauliX`,
  `Papers.arxiv_2211_02844.pauliY`, `Papers.arxiv_2211_02844.pauliZ`,
  `Papers.arxiv_2211_02844.pauliPlus`, `Papers.arxiv_2211_02844.pauliMinus`,
  `Papers.arxiv_2211_02844.numOp_eq_one_sub_pauliZ`,
  `Papers.arxiv_2211_02844.vacOp_eq_one_add_pauliZ`.
- Unnumbered display (ll. 2504–2513): `Papers.arxiv_2211_02844.asepHamiltonianC`,
  `Papers.arxiv_2211_02844.asepHamiltonianC_eq_pauli`.
- Unnumbered display (l. 2516), `\label{E0def}` (l. 2526), and `\label{HXXZ}` (ll. 2602–2619):
  `Papers.arxiv_2211_02844.xxzTransform`, `Papers.arxiv_2211_02844.xxzE0`,
  `Papers.arxiv_2211_02844.xxzHamiltonian`,
  `Papers.arxiv_2211_02844.inv_xxzTransform_mul_asepHamiltonianC_mul_xxzTransform`.

## Formalization notes

1. **Upper product limit in `\hat{Q}` (line 2516)**: Source writes
   $\hat{Q} := \prod_{k=L_-}^{L_+-1} q^{k \hat{n}_k}$, omitting the right boundary factor
   $q^{L_+ \hat{n}_{L_+}}$. Without that factor, the last bulk bond $(L_+-1, L_+)$ and the right
   boundary term are not transformed by $q^{L_+}$, so $\hat{Q}^{-1} H \hat{Q} \ne H^{\mathrm{XXZ}}$
   whenever $r \ne \ell$ (`erratum_xxzTransform_limit_counterexample`). Taking the product over all
   $k \in [L_-, L_+]$ restores the exact identity `\eref{HXXZ}`
   (`inv_xxzTransform_mul_asepHamiltonianC_mul_xxzTransform`; see
   `Papers/arxiv_2211_02844/README.md` `## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_2211_02844

open Finset Matrix ProbabilityTheory

/-! ### 1. Pauli matrices and algebraic identities -/

section PauliMatrices

/-- Pauli matrix `σ^x` in the spin basis `(false = 0, true = 1)`. -/
def pauliX : Matrix Bool Bool ℂ :=
  Matrix.of fun a b ↦ match a, b with
    | false, true => 1
    | true, false => 1
    | _, _ => 0

/-- Pauli matrix `σ^y` in the spin basis `(false = 0, true = 1)`. -/
def pauliY : Matrix Bool Bool ℂ :=
  Matrix.of fun a b ↦ match a, b with
    | false, true => -Complex.I
    | true, false => Complex.I
    | _, _ => 0

/-- Pauli matrix `σ^z` in the spin basis `(false = 0, true = 1)`. -/
def pauliZ : Matrix Bool Bool ℂ :=
  Matrix.of fun a b ↦ match a, b with
    | false, false => 1
    | true, true => -1
    | _, _ => 0

/-- Particle annihilation operator `σ^+ = (σ^x + i σ^y) / 2` (`Def:localmatrices`). -/
noncomputable def pauliPlus : Matrix Bool Bool ℂ :=
  ((1 / 2 : ℂ)) • (pauliX + Complex.I • pauliY)

/-- Particle creation operator `σ^- = (σ^x - i σ^y) / 2` (`Def:localmatrices`). -/
noncomputable def pauliMinus : Matrix Bool Bool ℂ :=
  ((1 / 2 : ℂ)) • (pauliX - Complex.I • pauliY)

/-- Entrywise evaluation of `Papers.arxiv_2211_02844.pauliX`. -/
@[simp] lemma pauliX_apply (a b : Bool) :
    pauliX a b = match a, b with | false, true => 1 | true, false => 1 | _, _ => 0 := rfl

/-- Entrywise evaluation of `Papers.arxiv_2211_02844.pauliY`. -/
@[simp] lemma pauliY_apply (a b : Bool) :
    pauliY a b = match a, b with
      | false, true => -Complex.I | true, false => Complex.I | _, _ => 0 := rfl

/-- Entrywise evaluation of `Papers.arxiv_2211_02844.pauliZ`. -/
@[simp] lemma pauliZ_apply (a b : Bool) :
    pauliZ a b = match a, b with | false, false => 1 | true, true => -1 | _, _ => 0 := rfl

/-- Explicit matrix form of `Papers.arxiv_2211_02844.pauliPlus`. -/
theorem pauliPlus_eq :
    pauliPlus = Matrix.of fun a b ↦ match a, b with | false, true => 1 | _, _ => 0 := by
  ext a b
  cases a <;> cases b <;> simp [pauliPlus]
  ring

/-- Explicit matrix form of `Papers.arxiv_2211_02844.pauliMinus`. -/
theorem pauliMinus_eq :
    pauliMinus = Matrix.of fun a b ↦ match a, b with | true, false => 1 | _, _ => 0 := by
  ext a b
  cases a <;> cases b <;> simp [pauliMinus]
  ring

/-- Entrywise evaluation of `Papers.arxiv_2211_02844.pauliPlus`. -/
@[simp] lemma pauliPlus_apply (a b : Bool) :
    pauliPlus a b = match a, b with | false, true => 1 | _, _ => 0 := by
  rw [pauliPlus_eq]; rfl

/-- Entrywise evaluation of `Papers.arxiv_2211_02844.pauliMinus`. -/
@[simp] lemma pauliMinus_apply (a b : Bool) :
    pauliMinus a b = match a, b with | true, false => 1 | _, _ => 0 := by
  rw [pauliMinus_eq]; rfl

/-- Particle number projector identity `\hat{n} = (\mathds{1} - σ^z) / 2`
(`Def:localmatrices`). -/
theorem numOp_eq_one_sub_pauliZ :
    (numOp : Matrix Bool Bool ℂ) = (1 / 2 : ℂ) • (1 - pauliZ) := by
  ext a b
  cases a <;> cases b <;> simp; ring

/-- Vacancy projector identity `\hat{v} = (\mathds{1} + σ^z) / 2` (`Def:localmatrices`). -/
theorem vacOp_eq_one_add_pauliZ :
    (vacOp : Matrix Bool Bool ℂ) = (1 / 2 : ℂ) • (1 + pauliZ) := by
  ext a b
  cases a <;> cases b <;> simp; ring

/-- Identity `numOp + vacOp = 1` on `Bool`. -/
theorem numOp_add_vacOp : (numOp : Matrix Bool Bool ℂ) + vacOp = 1 := by
  ext a b; cases a <;> cases b <;> simp

/-- Identity `vacOp - numOp = pauliZ` on `Bool`. -/
theorem vacOp_sub_numOp : (vacOp : Matrix Bool Bool ℂ) - numOp = pauliZ := by
  ext a b; cases a <;> cases b <;> simp

/-- Product of adjacent local operators equals a single bond operator with tensor entries. -/
theorem localOp_mul_localOp_succ {R : Type*} [Semiring R] {L : ℕ} (k : Fin L)
    (hk : k.val + 1 < L) (A B : Matrix Bool Bool R) :
    localOp k A * localOp ⟨k.val + 1, hk⟩ B =
      bondOp k hk (Matrix.of fun p q ↦ A p.1 q.1 * B p.2 q.2) := by
  rw [localOp_eq_bondOp_left k hk A, localOp_eq_bondOp_right k hk B, bondOp_mul]
  congr 1
  ext p q
  rw [Matrix.mul_apply, Matrix.of_apply]
  refine (Finset.sum_eq_single (q.1, p.2) ?_ (by simp)).trans (by simp)
  intro r _ hr
  by_cases h1 : p.2 = r.2 <;> by_cases h2 : r.1 = q.1
  · exfalso; exact hr (Prod.ext h2 h1.symm)
  · simp [h1, h2]
  · simp [h1]
  · simp [h1]

/-- Two-site spin-flip identity `σ^x_k σ^x_{k+1} + σ^y_k σ^y_{k+1} =
2 (σ^+_k σ^-_{k+1} + σ^-_k σ^+_{k+1})`. -/
theorem pauliX_bond_add_pauliY_bond {L : ℕ} (k : Fin L) (hk : k.val + 1 < L) :
    localOp k pauliX * localOp ⟨k.val + 1, hk⟩ pauliX +
        localOp k pauliY * localOp ⟨k.val + 1, hk⟩ pauliY =
      (2 : ℂ) • (localOp k pauliPlus * localOp ⟨k.val + 1, hk⟩ pauliMinus +
        localOp k pauliMinus * localOp ⟨k.val + 1, hk⟩ pauliPlus) := by
  simp only [localOp_mul_localOp_succ, ← bondOp_add, ← bondOp_smul]
  congr 1
  ext p q
  rcases p with ⟨a, b⟩; rcases q with ⟨c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> simp <;> ring

end PauliMatrices

/-! ### 2. Complexified ASEP Hamiltonian in Pauli form -/

section ComplexHamiltonian

/-- Complexification `H : Matrix (SpinConfig L) (SpinConfig L) ℂ` of `asepHamiltonian`. -/
noncomputable def asepHamiltonianC {L : ℕ} (hL : 2 ≤ L) (r ℓ α β γ δ : ℝ) :
    Matrix (SpinConfig L) (SpinConfig L) ℂ :=
  (asepHamiltonian hL r ℓ α β γ δ).map Complex.ofReal

/-- Definitional expansion of `Papers.arxiv_2211_02844.asepHamiltonianC`. -/
lemma asepHamiltonianC_def {L : ℕ} (hL : 2 ≤ L) (r ℓ α β γ δ : ℝ) :
    asepHamiltonianC hL r ℓ α β γ δ = (asepHamiltonian hL r ℓ α β γ δ).map Complex.ofReal := rfl

private lemma localOp_map_ofReal {L : ℕ} (k : Fin L) (A : Matrix Bool Bool ℝ) :
    (localOp k A).map Complex.ofReal = localOp k (A.map Complex.ofReal) := by
  ext η η'
  simp only [Matrix.map_apply, localOp_apply]
  split_ifs <;> simp

private lemma bondOp_map_ofReal {L : ℕ} (k : Fin L) (hk : k.val + 1 < L)
    (B : Matrix (Bool × Bool) (Bool × Bool) ℝ) :
    (bondOp k hk B).map Complex.ofReal = bondOp k hk (B.map Complex.ofReal) := by
  ext η η'
  simp only [Matrix.map_apply, bondOp_apply]
  split_ifs <;> simp

private lemma wBulkMat_transpose_ofReal (r ℓ : ℝ) :
    ((wBulkMat r ℓ)ᵀ).map Complex.ofReal =
      Matrix.of fun p q : Bool × Bool ↦
        (r : ℂ) * (pauliPlus p.1 q.1 * pauliMinus p.2 q.2 -
            (numOp : Matrix Bool Bool ℂ) p.1 q.1 * (vacOp : Matrix Bool Bool ℂ) p.2 q.2) +
          (ℓ : ℂ) * (pauliMinus p.1 q.1 * pauliPlus p.2 q.2 -
            (vacOp : Matrix Bool Bool ℂ) p.1 q.1 * (numOp : Matrix Bool Bool ℂ) p.2 q.2) := by
  ext p q
  rcases p with ⟨a, b⟩; rcases q with ⟨c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> simp

private lemma wMinusMat_transpose_ofReal (α γ : ℝ) :
    ((wMinusMat α γ)ᵀ).map Complex.ofReal =
      (α : ℂ) • (pauliMinus - vacOp) + (γ : ℂ) • (pauliPlus - numOp) := by
  ext a b
  cases a <;> cases b <;> simp

private lemma wPlusMat_transpose_ofReal (β δ : ℝ) :
    ((wPlusMat β δ)ᵀ).map Complex.ofReal =
      (δ : ℂ) • (pauliMinus - vacOp) + (β : ℂ) • (pauliPlus - numOp) := by
  ext a b
  cases a <;> cases b <;> simp

/-- Pauli operator expansion of `asepHamiltonianC` (Appendix A, ll. 2504–2513). -/
theorem asepHamiltonianC_eq_pauli {L : ℕ} (hL : 2 ≤ L) (r ℓ α β γ δ : ℝ) :
    asepHamiltonianC hL r ℓ α β γ δ =
      -(∑ k : Fin L, if hk : k.val + 1 < L then
          (r : ℂ) • (localOp k pauliPlus * localOp ⟨k.val + 1, hk⟩ pauliMinus -
              localOp k numOp * localOp ⟨k.val + 1, hk⟩ vacOp) +
            (ℓ : ℂ) • (localOp k pauliMinus * localOp ⟨k.val + 1, hk⟩ pauliPlus -
              localOp k vacOp * localOp ⟨k.val + 1, hk⟩ numOp)
        else 0) -
        ((α : ℂ) • (localOp ⟨0, by omega⟩ pauliMinus - localOp ⟨0, by omega⟩ vacOp) +
         (γ : ℂ) • (localOp ⟨0, by omega⟩ pauliPlus - localOp ⟨0, by omega⟩ numOp) +
         (δ : ℂ) • (localOp ⟨L - 1, by omega⟩ pauliMinus - localOp ⟨L - 1, by omega⟩ vacOp) +
         (β : ℂ) • (localOp ⟨L - 1, by omega⟩ pauliPlus - localOp ⟨L - 1, by omega⟩ numOp)) := by
  rw [asepHamiltonianC_def, asepHamiltonian_eq_neg_transpose_w]
  have hmap_sum :
      ∀ f : Fin L → Matrix (SpinConfig L) (SpinConfig L) ℝ,
        (∑ k : Fin L, f k).map Complex.ofReal = ∑ k : Fin L, (f k).map Complex.ofReal := by
    intro f; ext η η'; simp only [Matrix.map_apply, Matrix.sum_apply, Complex.ofReal_sum]
  have hmap_sub :
      ∀ A B : Matrix (SpinConfig L) (SpinConfig L) ℝ,
        (A - B).map Complex.ofReal = A.map Complex.ofReal - B.map Complex.ofReal := by
    intro A B; ext η η'; simp
  have hmap_neg :
      ∀ A : Matrix (SpinConfig L) (SpinConfig L) ℝ,
        (-A).map Complex.ofReal = -(A.map Complex.ofReal) := by
    intro A; ext η η'; simp
  rw [hmap_sub, hmap_sub, hmap_neg, hmap_sum]
  have hbulk :
      (∑ k : Fin L,
          (if hk : k.val + 1 < L then bondOp k hk (wBulkMat r ℓ)ᵀ else 0).map Complex.ofReal) =
        ∑ k : Fin L, if hk : k.val + 1 < L then
            (r : ℂ) • (localOp k pauliPlus * localOp ⟨k.val + 1, hk⟩ pauliMinus -
                localOp k numOp * localOp ⟨k.val + 1, hk⟩ vacOp) +
              (ℓ : ℂ) • (localOp k pauliMinus * localOp ⟨k.val + 1, hk⟩ pauliPlus -
                localOp k vacOp * localOp ⟨k.val + 1, hk⟩ numOp)
          else 0 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : k.val + 1 < L
    · rw [dite_eq_left hk, dite_eq_left hk, bondOp_map_ofReal, wBulkMat_transpose_ofReal,
        localOp_mul_localOp_succ k hk pauliPlus pauliMinus,
        localOp_mul_localOp_succ k hk numOp vacOp,
        localOp_mul_localOp_succ k hk pauliMinus pauliPlus,
        localOp_mul_localOp_succ k hk vacOp numOp]
      ext η η'
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        bondOp_apply, Matrix.of_apply]
      split_ifs <;> simp
    · simp [hk]
  rw [hbulk, localOp_map_ofReal, localOp_map_ofReal, wMinusMat_transpose_ofReal,
    wPlusMat_transpose_ofReal, localOp_add, localOp_add, localOp_smul, localOp_smul,
    localOp_smul, localOp_smul, localOp_sub, localOp_sub, localOp_sub, localOp_sub]
  abel

end ComplexHamiltonian

/-! ### 3. Symmetrizing similarity transformation and XXZ Hamiltonian -/

section XXZSimilarity

/-- Diagonal symmetrizing similarity matrix `\hat{Q} = \prod_{k=L_-}^{L_+} q^{k \hat{n}_k}` on
`SpinConfig L` for integer lattice offset `Lm` (with site `i` representing `Lm + i` and corrected
upper product limit `L_+` rather than `L_+ - 1`). -/
noncomputable def xxzTransform (Lm : ℤ) {L : ℕ} (q : ℂ) : Matrix (SpinConfig L) (SpinConfig L) ℂ :=
  Matrix.diagonal fun η ↦ ∏ i : Fin L, if η i then q ^ (Lm + (i.val : ℤ)) else 1

/-- Definitional expansion of `Papers.arxiv_2211_02844.xxzTransform`. -/
lemma xxzTransform_def (Lm : ℤ) {L : ℕ} (q : ℂ) :
    xxzTransform Lm (L := L) q =
      Matrix.diagonal fun η ↦ ∏ i : Fin L, if η i then q ^ (Lm + (i.val : ℤ)) else 1 := rfl

/-- Entrywise evaluation of `Papers.arxiv_2211_02844.xxzTransform` on the diagonal. -/
@[simp] lemma xxzTransform_apply_diag (Lm : ℤ) {L : ℕ} (q : ℂ) (η : SpinConfig L) :
    xxzTransform Lm q η η = ∏ i : Fin L, if η i then q ^ (Lm + (i.val : ℤ)) else 1 := by
  simp [xxzTransform_def]

/-- Off-diagonal entries of `Papers.arxiv_2211_02844.xxzTransform` vanish. -/
@[simp] lemma xxzTransform_apply_of_ne (Lm : ℤ) {L : ℕ} (q : ℂ) {η η' : SpinConfig L}
    (hne : η ≠ η') : xxzTransform Lm q η η' = 0 := by
  simp [xxzTransform_def, hne]

private lemma localOp_diagonal {R : Type*} [Zero R] {L : ℕ} (k : Fin L) (f : Bool → R) :
    localOp k (Matrix.diagonal f) = Matrix.diagonal fun η ↦ f (η k) := by
  ext η η'
  rw [localOp_apply, Matrix.diagonal_apply]
  by_cases h : ∀ j : Fin L, j ≠ k → η j = η' j
  · rw [ite_eq_left h, Matrix.diagonal_apply]
    by_cases he : η k = η' k
    · have hee' : η = η' := funext fun j ↦ if hj : j = k then hj ▸ he else h j hj
      simp [hee']
    · have hee' : η ≠ η' := fun hee' ↦ he (congr_fun hee' k)
      simp [he, hee']
  · rw [ite_eq_right h]
    have hee' : η ≠ η' := fun hee' ↦ h fun j _ ↦ hee' ▸ rfl
    simp [hee']

private lemma noncommProd_localOp_diagonal {L : ℕ} (s : Finset (Fin L)) (d : Fin L → Bool → ℂ)
    (hcomm : (s : Set (Fin L)).Pairwise
      (Function.onFun Commute fun k ↦ localOp k (Matrix.diagonal (d k)))) :
    s.noncommProd (fun k ↦ localOp k (Matrix.diagonal (d k))) hcomm =
      Matrix.diagonal fun η ↦ ∏ i ∈ s, d i (η i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.noncommProd_empty]
    ext η η'
    by_cases h : η = η'
    · subst h; simp
    · simp [h]
  | @insert a s ha ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha, ih, localOp_diagonal,
      Matrix.diagonal_mul_diagonal]
    ext η η'
    by_cases h : η = η'
    · subst h; simp [Finset.prod_insert ha]
    · simp [h]

/-- Factorization of `xxzTransform Lm q` as the ordered product of commuting local diagonal
factors `localOp k (diag(1, q ^ (Lm + k)))`. -/
theorem xxzTransform_eq_prod_localOp (Lm : ℤ) (L : ℕ) (q : ℂ) :
    xxzTransform Lm (L := L) q =
      Finset.univ.noncommProd
        (fun k : Fin L ↦
          localOp k (Matrix.diagonal fun b : Bool ↦ if b then q ^ (Lm + (k.val : ℤ)) else 1))
        (fun _a _ _b _ hab ↦ localOp_comm_of_ne hab _ _) := by
  rw [xxzTransform_def]
  exact (noncommProd_localOp_diagonal Finset.univ
    (fun k b ↦ if b then q ^ (Lm + (k.val : ℤ)) else 1) _).symm

/-- Product identity `xxzTransform Lm q * xxzTransform Lm q⁻¹ = 1` for nonzero `q`. -/
theorem xxzTransform_mul_invArg (Lm : ℤ) (L : ℕ) {q : ℂ} (hq : q ≠ 0) :
    xxzTransform Lm (L := L) q * xxzTransform Lm (L := L) q⁻¹ = 1 := by
  rw [xxzTransform_def, xxzTransform_def, Matrix.diagonal_mul_diagonal]
  have hdiag : (fun η : SpinConfig L ↦
      (∏ i : Fin L, if η i then q ^ (Lm + (i.val : ℤ)) else 1) *
        (∏ i : Fin L, if η i then (q⁻¹) ^ (Lm + (i.val : ℤ)) else 1)) = fun _ ↦ 1 := by
    funext η
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    cases η i
    · simp
    · simp only [ite_true, _root_.inv_zpow, mul_inv_cancel₀ (zpow_ne_zero _ hq)]
  rw [hdiag, Matrix.diagonal_one]

/-- Product identity `xxzTransform Lm q⁻¹ * xxzTransform Lm q = 1` for nonzero `q`. -/
theorem xxzTransform_invArg_mul (Lm : ℤ) (L : ℕ) {q : ℂ} (hq : q ≠ 0) :
    xxzTransform Lm (L := L) q⁻¹ * xxzTransform Lm (L := L) q = 1 := by
  simpa only [inv_inv] using xxzTransform_mul_invArg Lm L (inv_ne_zero hq)

/-- Explicit matrix inverse `(xxzTransform Lm q)⁻¹ = xxzTransform Lm q⁻¹` for nonzero `q`. -/
theorem xxzTransform_inv_eq (Lm : ℤ) (L : ℕ) {q : ℂ} (hq : q ≠ 0) :
    (xxzTransform Lm (L := L) q)⁻¹ = xxzTransform Lm (L := L) q⁻¹ :=
  Matrix.inv_eq_right_inv (xxzTransform_mul_invArg Lm L hq)

/-- Right inverse identity `xxzTransform Lm q * (xxzTransform Lm q)⁻¹ = 1` for nonzero `q`. -/
theorem xxzTransform_mul_inv (Lm : ℤ) (L : ℕ) {q : ℂ} (hq : q ≠ 0) :
    xxzTransform Lm (L := L) q * (xxzTransform Lm (L := L) q)⁻¹ = 1 := by
  rw [xxzTransform_inv_eq Lm L hq, xxzTransform_mul_invArg Lm L hq]

/-- Left inverse identity `(xxzTransform Lm q)⁻¹ * xxzTransform Lm q = 1` for nonzero `q`. -/
theorem inv_mul_xxzTransform (Lm : ℤ) (L : ℕ) {q : ℂ} (hq : q ≠ 0) :
    (xxzTransform Lm (L := L) q)⁻¹ * xxzTransform Lm (L := L) q = 1 := by
  rw [xxzTransform_inv_eq Lm L hq, xxzTransform_invArg_mul Lm L hq]

/-- Similarity action of `xxzTransform Lm q` on a single-site operator `localOp k A`. -/
theorem inv_xxzTransform_mul_localOp_mul_xxzTransform (Lm : ℤ) {L : ℕ} {q : ℂ} (hq : q ≠ 0)
    (k : Fin L) (A : Matrix Bool Bool ℂ) :
    (xxzTransform Lm (L := L) q)⁻¹ * localOp k A * xxzTransform Lm (L := L) q =
      localOp k
        (Matrix.diagonal (fun b : Bool ↦ if b then (q ^ (Lm + (k.val : ℤ)))⁻¹ else 1) * A *
          Matrix.diagonal (fun b : Bool ↦ if b then q ^ (Lm + (k.val : ℤ)) else 1)) := by
  rw [xxzTransform_inv_eq Lm L hq, xxzTransform_def, xxzTransform_def]
  ext η η'
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, localOp_apply, localOp_apply]
  by_cases h : ∀ j : Fin L, j ≠ k → η j = η' j
  · rw [ite_eq_left h, ite_eq_left h, Matrix.mul_diagonal, Matrix.diagonal_mul]
    have hrest :
        (∏ i ∈ Finset.univ.erase k, if η i then (q⁻¹) ^ (Lm + (i.val : ℤ)) else 1) *
          (∏ i ∈ Finset.univ.erase k, if η' i then q ^ (Lm + (i.val : ℤ)) else 1) = 1 := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun i hi ↦ ?_
      have hik : i ≠ k := Finset.ne_of_mem_erase hi
      rw [← h i hik]
      cases η i
      · simp
      · simp only [ite_true]
        rw [_root_.inv_zpow, inv_mul_cancel₀ (zpow_ne_zero _ hq)]
    have hsplit1 :
        (∏ i : Fin L, if η i then (q⁻¹) ^ (Lm + (i.val : ℤ)) else 1) =
          (if η k then (q⁻¹) ^ (Lm + (k.val : ℤ)) else 1) *
            ∏ i ∈ Finset.univ.erase k, if η i then (q⁻¹) ^ (Lm + (i.val : ℤ)) else 1 :=
      (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)).symm
    have hsplit2 :
        (∏ i : Fin L, if η' i then q ^ (Lm + (i.val : ℤ)) else 1) =
          (if η' k then q ^ (Lm + (k.val : ℤ)) else 1) *
            ∏ i ∈ Finset.univ.erase k, if η' i then q ^ (Lm + (i.val : ℤ)) else 1 :=
      (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)).symm
    rw [hsplit1, hsplit2]
    calc
      ((if η k then (q⁻¹) ^ (Lm + (k.val : ℤ)) else 1) *
            ∏ i ∈ Finset.univ.erase k, if η i then (q⁻¹) ^ (Lm + (i.val : ℤ)) else 1) *
          A (η k) (η' k) *
          ((if η' k then q ^ (Lm + (k.val : ℤ)) else 1) *
            ∏ i ∈ Finset.univ.erase k, if η' i then q ^ (Lm + (i.val : ℤ)) else 1)
          = (if η k then (q⁻¹) ^ (Lm + (k.val : ℤ)) else 1) * A (η k) (η' k) *
              (if η' k then q ^ (Lm + (k.val : ℤ)) else 1) *
              ((∏ i ∈ Finset.univ.erase k, if η i then (q⁻¹) ^ (Lm + (i.val : ℤ)) else 1) *
                ∏ i ∈ Finset.univ.erase k, if η' i then q ^ (Lm + (i.val : ℤ)) else 1) := by
            ring
      _ = (if η k then (q ^ (Lm + (k.val : ℤ)))⁻¹ else 1) * A (η k) (η' k) *
            (if η' k then q ^ (Lm + (k.val : ℤ)) else 1) := by
            rw [hrest, mul_one, _root_.inv_zpow]
  · rw [ite_eq_right h, ite_eq_right h, mul_zero, zero_mul]

private lemma inv_xxzTransform_mul_localOp_pauliPlus (Lm : ℤ) {L : ℕ} {q : ℂ} (hq : q ≠ 0)
    (k : Fin L) :
    (xxzTransform Lm (L := L) q)⁻¹ * localOp k pauliPlus * xxzTransform Lm (L := L) q =
      q ^ (Lm + (k.val : ℤ)) • localOp k pauliPlus := by
  rw [inv_xxzTransform_mul_localOp_mul_xxzTransform Lm hq k pauliPlus, ← localOp_smul]
  congr 1
  ext a b
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  cases a <;> cases b <;> simp

private lemma inv_xxzTransform_mul_localOp_pauliMinus (Lm : ℤ) {L : ℕ} {q : ℂ} (hq : q ≠ 0)
    (k : Fin L) :
    (xxzTransform Lm (L := L) q)⁻¹ * localOp k pauliMinus * xxzTransform Lm (L := L) q =
      q ^ (-(Lm + (k.val : ℤ))) • localOp k pauliMinus := by
  rw [inv_xxzTransform_mul_localOp_mul_xxzTransform Lm hq k pauliMinus, ← localOp_smul]
  congr 1
  ext a b
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  cases a <;> cases b
  · simp
  · simp
  · simp [← _root_.zpow_neg, add_comm]
  · simp

private lemma inv_xxzTransform_mul_localOp_numOp (Lm : ℤ) {L : ℕ} {q : ℂ} (hq : q ≠ 0)
    (k : Fin L) :
    (xxzTransform Lm (L := L) q)⁻¹ * localOp k (numOp (R := ℂ)) * xxzTransform Lm (L := L) q =
      localOp k (numOp (R := ℂ)) := by
  rw [inv_xxzTransform_mul_localOp_mul_xxzTransform Lm hq k (numOp (R := ℂ))]
  congr 1
  ext a b
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  cases a <;> cases b <;> simp [inv_mul_cancel₀ (zpow_ne_zero _ hq)]

private lemma inv_xxzTransform_mul_localOp_vacOp (Lm : ℤ) {L : ℕ} {q : ℂ} (hq : q ≠ 0)
    (k : Fin L) :
    (xxzTransform Lm (L := L) q)⁻¹ * localOp k (vacOp (R := ℂ)) * xxzTransform Lm (L := L) q =
      localOp k (vacOp (R := ℂ)) := by
  rw [inv_xxzTransform_mul_localOp_mul_xxzTransform Lm hq k (vacOp (R := ℂ))]
  congr 1
  ext a b
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  cases a <;> cases b <;> simp

private lemma inv_xxzTransform_conj_mul (Lm : ℤ) {L : ℕ} {q : ℂ} (hq : q ≠ 0)
    (A B : Matrix (SpinConfig L) (SpinConfig L) ℂ) :
    (xxzTransform Lm q)⁻¹ * (A * B) * xxzTransform Lm q =
      ((xxzTransform Lm q)⁻¹ * A * xxzTransform Lm q) *
        ((xxzTransform Lm q)⁻¹ * B * xxzTransform Lm q) := by
  calc
    (xxzTransform Lm q)⁻¹ * (A * B) * xxzTransform Lm q
        = (xxzTransform Lm q)⁻¹ * A * (xxzTransform Lm q * (xxzTransform Lm q)⁻¹) * B *
            xxzTransform Lm q := by
          rw [xxzTransform_mul_inv Lm L hq]; simp [Matrix.mul_assoc]
    _ = ((xxzTransform Lm q)⁻¹ * A * xxzTransform Lm q) *
          ((xxzTransform Lm q)⁻¹ * B * xxzTransform Lm q) := by
          simp only [Matrix.mul_assoc]

private lemma inv_xxzTransform_bond_pm (Lm : ℤ) {L : ℕ} {q : ℂ} (hq : q ≠ 0)
    (k : Fin L) (hk : k.val + 1 < L) :
    (xxzTransform Lm q)⁻¹ * (localOp k pauliPlus * localOp ⟨k.val + 1, hk⟩ pauliMinus) *
        xxzTransform Lm q =
      q⁻¹ • (localOp k pauliPlus * localOp ⟨k.val + 1, hk⟩ pauliMinus) := by
  rw [inv_xxzTransform_conj_mul Lm hq, inv_xxzTransform_mul_localOp_pauliPlus Lm hq,
    inv_xxzTransform_mul_localOp_pauliMinus Lm hq, smul_mul_smul_comm, ← zpow_add₀ hq]
  have hexp : Lm + (k.val : ℤ) + -(Lm + ((⟨k.val + 1, hk⟩ : Fin L).val : ℤ)) = -1 := by
    dsimp; ring
  rw [hexp, _root_.zpow_neg_one]

private lemma inv_xxzTransform_bond_mp (Lm : ℤ) {L : ℕ} {q : ℂ} (hq : q ≠ 0)
    (k : Fin L) (hk : k.val + 1 < L) :
    (xxzTransform Lm q)⁻¹ * (localOp k pauliMinus * localOp ⟨k.val + 1, hk⟩ pauliPlus) *
        xxzTransform Lm q =
      q • (localOp k pauliMinus * localOp ⟨k.val + 1, hk⟩ pauliPlus) := by
  rw [inv_xxzTransform_conj_mul Lm hq, inv_xxzTransform_mul_localOp_pauliMinus Lm hq,
    inv_xxzTransform_mul_localOp_pauliPlus Lm hq, smul_mul_smul_comm, ← zpow_add₀ hq]
  have hexp : -(Lm + (k.val : ℤ)) + (Lm + ((⟨k.val + 1, hk⟩ : Fin L).val : ℤ)) = 1 := by
    dsimp; ring
  rw [hexp, zpow_one]

private lemma inv_xxzTransform_bond_nv (Lm : ℤ) {L : ℕ} {q : ℂ} (hq : q ≠ 0)
    (k : Fin L) (hk : k.val + 1 < L) :
    (xxzTransform Lm q)⁻¹ *
        (localOp k (numOp (R := ℂ)) * localOp ⟨k.val + 1, hk⟩ (vacOp (R := ℂ))) *
        xxzTransform Lm q =
      localOp k (numOp (R := ℂ)) * localOp ⟨k.val + 1, hk⟩ (vacOp (R := ℂ)) := by
  rw [inv_xxzTransform_conj_mul Lm hq, inv_xxzTransform_mul_localOp_numOp Lm hq,
    inv_xxzTransform_mul_localOp_vacOp Lm hq]

private lemma inv_xxzTransform_bond_vn (Lm : ℤ) {L : ℕ} {q : ℂ} (hq : q ≠ 0)
    (k : Fin L) (hk : k.val + 1 < L) :
    (xxzTransform Lm q)⁻¹ *
        (localOp k (vacOp (R := ℂ)) * localOp ⟨k.val + 1, hk⟩ (numOp (R := ℂ))) *
        xxzTransform Lm q =
      localOp k (vacOp (R := ℂ)) * localOp ⟨k.val + 1, hk⟩ (numOp (R := ℂ)) := by
  rw [inv_xxzTransform_conj_mul Lm hq, inv_xxzTransform_mul_localOp_vacOp Lm hq,
    inv_xxzTransform_mul_localOp_numOp Lm hq]

private lemma bondOp_sub {R : Type*} {L : ℕ} [AddGroup R] (k : Fin L) (hk : k.val + 1 < L)
    (A B : Matrix (Bool × Bool) (Bool × Bool) R) :
    bondOp k hk (A - B) = bondOp k hk A - bondOp k hk B := by
  rw [sub_eq_add_neg, bondOp_add, bondOp_neg, ← sub_eq_add_neg]

private lemma bond_numVac_comb {L : ℕ} (r ℓ : ℂ) (k : Fin L) (hk : k.val + 1 < L) :
    r • (localOp k (numOp (R := ℂ)) * localOp ⟨k.val + 1, hk⟩ (vacOp (R := ℂ))) +
        ℓ • (localOp k (vacOp (R := ℂ)) * localOp ⟨k.val + 1, hk⟩ (numOp (R := ℂ))) =
      ((r + ℓ) / 4) • ((1 : Matrix (SpinConfig L) (SpinConfig L) ℂ) -
          localOp k pauliZ * localOp ⟨k.val + 1, hk⟩ pauliZ) +
        ((r - ℓ) / 4) • (localOp ⟨k.val + 1, hk⟩ pauliZ - localOp k pauliZ) := by
  have h1 : (1 : Matrix (SpinConfig L) (SpinConfig L) ℂ) =
      localOp k (1 : Matrix Bool Bool ℂ) * localOp ⟨k.val + 1, hk⟩ (1 : Matrix Bool Bool ℂ) := by
    rw [localOp_one, localOp_one, mul_one]
  have hZdiff :
      localOp ⟨k.val + 1, hk⟩ (pauliZ : Matrix Bool Bool ℂ) - localOp k pauliZ =
        localOp k (1 : Matrix Bool Bool ℂ) * localOp ⟨k.val + 1, hk⟩ pauliZ -
          localOp k pauliZ * localOp ⟨k.val + 1, hk⟩ (1 : Matrix Bool Bool ℂ) := by
    simp only [localOp_one, one_mul, mul_one]
  rw [h1, hZdiff]
  simp only [localOp_mul_localOp_succ, ← bondOp_smul, ← bondOp_sub, ← bondOp_add]
  congr 1
  ext p q
  rcases p with ⟨a, b⟩; rcases q with ⟨c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> simp <;> ring

private lemma site_vacNum_comb {L : ℕ} (a g : ℂ) (k : Fin L) :
    a • localOp k (vacOp (R := ℂ)) + g • localOp k (numOp (R := ℂ)) =
      ((a + g) / 2) • (1 : Matrix (SpinConfig L) (SpinConfig L) ℂ) +
        ((a - g) / 2) • localOp k pauliZ := by
  rw [← localOp_one (R := ℂ) k, ← localOp_smul, ← localOp_smul, ← localOp_smul,
    ← localOp_smul, ← localOp_add, ← localOp_add]
  congr 1
  ext x y
  cases x <;> cases y <;> simp <;> ring

private lemma sum_localOp_diff_succ {L : ℕ} (hL : 2 ≤ L) (A : Matrix Bool Bool ℂ) :
    (∑ k : Fin L, if hk : k.val + 1 < L then
        localOp ⟨k.val + 1, hk⟩ A - localOp k A else 0) =
      localOp ⟨L - 1, by omega⟩ A - localOp ⟨0, by omega⟩ A := by
  let g : ℕ → Matrix (SpinConfig L) (SpinConfig L) ℂ := fun n ↦
    if hn : n < L then localOp ⟨n, hn⟩ A else 0
  let f : ℕ → Matrix (SpinConfig L) (SpinConfig L) ℂ := fun n ↦
    if hn1 : n + 1 < L then
      localOp ⟨n + 1, hn1⟩ A - localOp ⟨n, Nat.lt_of_succ_lt hn1⟩ A
    else 0
  have hf :
      (∑ k : Fin L, if hk : k.val + 1 < L then
          localOp ⟨k.val + 1, hk⟩ A - localOp k A else 0) = ∑ k : Fin L, f k.val := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : k.val + 1 < L
    · simp [f, hk]
    · simp [f, hk]
  rw [hf, Fin.sum_univ_eq_sum_range]
  have hrange : ∑ n ∈ Finset.range L, f n = ∑ n ∈ Finset.range ((L - 1) + 1), f n := by
    congr 2; omega
  have hlast : f (L - 1) = 0 := by
    dsimp only [f]
    rw [dite_eq_right (by omega)]
  have htele : ∑ n ∈ Finset.range (L - 1), f n = ∑ n ∈ Finset.range (L - 1), (g (n + 1) - g n) := by
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn1 : n + 1 < L := by rw [Finset.mem_range] at hn; omega
    have hn0 : n < L := by omega
    simp only [f, g, hn1, hn0, dite_true]
  rw [hrange, Finset.sum_range_succ, hlast, add_zero, htele, Finset.sum_range_sub g (L - 1)]
  have h0 : 0 < L := by omega
  have hLm : L - 1 < L := by omega
  simp [g, h0, hLm]

private lemma sum_if_succ_const {L : ℕ} (hL : 2 ≤ L)
    (c : Matrix (SpinConfig L) (SpinConfig L) ℂ) :
    (∑ k : Fin L, if _hk : k.val + 1 < L then c else 0) = ((L - 1 : ℕ) : ℂ) • c := by
  have hsum : (∑ k : Fin L, if _hk : k.val + 1 < L then c else 0) =
      ∑ k ∈ Finset.univ.filter (fun k : Fin L ↦ k.val + 1 < L), c := by
    simp only [dite_eq_ite, ← Finset.sum_filter]
  have hcard : (Finset.univ.filter (fun k : Fin L ↦ k.val + 1 < L)).card = L - 1 := by
    have heq : Finset.univ.filter (fun k : Fin L ↦ k.val + 1 < L) =
        Finset.image (fun n : Fin (L - 1) ↦ ⟨n.val, by omega⟩) Finset.univ := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hk
        exact ⟨⟨k.val, by omega⟩, by ext; rfl⟩
      · rintro ⟨n, rfl⟩
        exact by dsimp; omega
    rw [heq, Finset.card_image_of_injective]
    · simp
    · intro a b hab
      ext
      simpa using congr_arg Fin.val hab
  rw [hsum, Finset.sum_const, hcard, ← Nat.cast_smul_eq_nsmul ℂ]

private lemma real_cosh_asepTheta {r ℓ : ℝ} (hr : 0 < r) (hℓ : 0 < ℓ) :
    (asepW r ℓ / 2) * Real.cosh (asepTheta r ℓ) = (r + ℓ) / 4 := by
  rw [Real.cosh_eq, exp_asepTheta hr hℓ, Real.exp_neg, exp_asepTheta hr hℓ]
  have hmul : asepW r ℓ * asepQ r ℓ = r := by rw [mul_comm]; exact asepQ_mul_asepW hr.le hℓ
  have hdiv : asepW r ℓ * (asepQ r ℓ)⁻¹ = ℓ := by
    rw [← div_eq_mul_inv]; exact asepW_div_asepQ hr hℓ.le
  linarith

private lemma complex_ofReal_asepQ_zpow {r ℓ : ℝ} (hr : 0 < r) (hℓ : 0 < ℓ) (k : ℤ) :
    ((asepQ r ℓ : ℂ) ^ k) = (Real.exp ((k : ℝ) * asepTheta r ℓ) : ℂ) := by
  have hreal : asepQ r ℓ ^ k = Real.exp ((k : ℝ) * asepTheta r ℓ) := by
    rw [← exp_asepTheta hr hℓ]
    cases k with
    | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast, ← Real.exp_nat_mul]; simp
    | negSucc n =>
      rw [zpow_negSucc, ← Real.exp_nat_mul, ← Real.exp_neg]
      congr 1; push_cast; ring
  rw [← hreal]
  norm_cast

/-- Ground-state offset `E_0 = (L - 1) cosh θ + (α + β + γ + δ) / w` (`\eref{E0def}`). -/
noncomputable def xxzE0 (L : ℕ) (r ℓ α β γ δ : ℝ) : ℝ :=
  ((L : ℝ) - 1) * Real.cosh (asepTheta r ℓ) + (α + β + γ + δ) / asepW r ℓ

/-- Definitional expansion of `Papers.arxiv_2211_02844.xxzE0`. -/
lemma xxzE0_def (L : ℕ) (r ℓ α β γ δ : ℝ) :
    xxzE0 L r ℓ α β γ δ =
      ((L : ℝ) - 1) * Real.cosh (asepTheta r ℓ) + (α + β + γ + δ) / asepW r ℓ := rfl

/-- Open XXZ quantum spin-chain Hamiltonian with non-diagonal boundary fields (`\eref{HXXZ}`). -/
noncomputable def xxzHamiltonian {L : ℕ} (hL : 2 ≤ L)
    (w θ e0 φm ψm φp ψp θm θp : ℝ) : Matrix (SpinConfig L) (SpinConfig L) ℂ :=
  -((w / 2 : ℂ) •
    ((∑ k : Fin L, if hk : k.val + 1 < L then
        localOp k pauliX * localOp ⟨k.val + 1, hk⟩ pauliX +
          localOp k pauliY * localOp ⟨k.val + 1, hk⟩ pauliY +
          (Real.cosh θ : ℂ) • (localOp k pauliZ * localOp ⟨k.val + 1, hk⟩ pauliZ)
      else 0) - (e0 : ℂ) • (1 : Matrix (SpinConfig L) (SpinConfig L) ℂ) +
      ((Real.sinh θ / (Real.sinh φm * Real.cosh ψm) : ℝ) : ℂ) •
        ((Real.exp (-θm) : ℂ) • localOp ⟨0, by omega⟩ pauliMinus +
          (Real.exp θm : ℂ) • localOp ⟨0, by omega⟩ pauliPlus +
          ((Real.sinh ψm * Real.cosh φm : ℝ) : ℂ) • localOp ⟨0, by omega⟩ pauliZ) +
      ((Real.sinh θ / (Real.sinh φp * Real.cosh ψp) : ℝ) : ℂ) •
        ((Real.exp (-θp) : ℂ) • localOp ⟨L - 1, by omega⟩ pauliMinus +
          (Real.exp θp : ℂ) • localOp ⟨L - 1, by omega⟩ pauliPlus -
          ((Real.sinh ψp * Real.cosh φp : ℝ) : ℂ) • localOp ⟨L - 1, by omega⟩ pauliZ)))

/-- Definitional expansion of `Papers.arxiv_2211_02844.xxzHamiltonian`. -/
lemma xxzHamiltonian_def {L : ℕ} (hL : 2 ≤ L) (w θ e0 φm ψm φp ψp θm θp : ℝ) :
    xxzHamiltonian hL w θ e0 φm ψm φp ψp θm θp =
      -((w / 2 : ℂ) •
        ((∑ k : Fin L, if hk : k.val + 1 < L then
            localOp k pauliX * localOp ⟨k.val + 1, hk⟩ pauliX +
              localOp k pauliY * localOp ⟨k.val + 1, hk⟩ pauliY +
              (Real.cosh θ : ℂ) • (localOp k pauliZ * localOp ⟨k.val + 1, hk⟩ pauliZ)
          else 0) - (e0 : ℂ) • (1 : Matrix (SpinConfig L) (SpinConfig L) ℂ) +
          ((Real.sinh θ / (Real.sinh φm * Real.cosh ψm) : ℝ) : ℂ) •
            ((Real.exp (-θm) : ℂ) • localOp ⟨0, by omega⟩ pauliMinus +
              (Real.exp θm : ℂ) • localOp ⟨0, by omega⟩ pauliPlus +
              ((Real.sinh ψm * Real.cosh φm : ℝ) : ℂ) • localOp ⟨0, by omega⟩ pauliZ) +
          ((Real.sinh θ / (Real.sinh φp * Real.cosh ψp) : ℝ) : ℂ) •
            ((Real.exp (-θp) : ℂ) • localOp ⟨L - 1, by omega⟩ pauliMinus +
              (Real.exp θp : ℂ) • localOp ⟨L - 1, by omega⟩ pauliPlus -
              ((Real.sinh ψp * Real.cosh φp : ℝ) : ℂ) •
                localOp ⟨L - 1, by omega⟩ pauliZ))) := rfl

/-- Exact similarity equivalence `\hat{Q}^{-1} H \hat{Q} = H^{XXZ}` (`\eref{HXXZ}`) under the
hyperbolic Nepomechie parametrization (`\eref{apar}`–`\eref{thetapdef}`). -/
theorem inv_xxzTransform_mul_asepHamiltonianC_mul_xxzTransform
    {Lm Lp : ℤ} (hLm : Lm < Lp) {r ℓ φm ψm φp ψp : ℝ}
    (hr : 0 < r) (hℓ : 0 < ℓ) (hφm : φm ≠ 0) (hφp : φp ≠ 0) :
    (xxzTransform Lm (L := latticeLen Lm Lp) (asepQ r ℓ : ℂ))⁻¹ *
        asepHamiltonianC (two_le_latticeLen_of_lt hLm) r ℓ
          (alphaHyp (asepW r ℓ) (asepTheta r ℓ) φm ψm)
          (betaHyp (asepW r ℓ) (asepTheta r ℓ) φp ψp)
          (gammaHyp (asepW r ℓ) (asepTheta r ℓ) φm ψm)
          (deltaHyp (asepW r ℓ) (asepTheta r ℓ) φp ψp) *
        xxzTransform Lm (L := latticeLen Lm Lp) (asepQ r ℓ : ℂ) =
      xxzHamiltonian (two_le_latticeLen_of_lt hLm) (asepW r ℓ) (asepTheta r ℓ)
        (xxzE0 (latticeLen Lm Lp) r ℓ
          (alphaHyp (asepW r ℓ) (asepTheta r ℓ) φm ψm)
          (betaHyp (asepW r ℓ) (asepTheta r ℓ) φp ψp)
          (gammaHyp (asepW r ℓ) (asepTheta r ℓ) φm ψm)
          (deltaHyp (asepW r ℓ) (asepTheta r ℓ) φp ψp))
        φm ψm φp ψp
        (thetaM (asepTheta r ℓ) φm ψm Lm)
        (thetaP (asepTheta r ℓ) φp ψp Lp) := by
  set L := latticeLen Lm Lp
  have hL2 : 2 ≤ L := two_le_latticeLen_of_lt hLm
  have h0lt : 0 < L := by omega
  have hL1lt : L - 1 < L := by omega
  have hLcoe : (L : ℤ) = Lp - Lm + 1 := latticeLen_coe_int hLm
  set q : ℝ := asepQ r ℓ
  set w : ℝ := asepW r ℓ
  set θ : ℝ := asepTheta r ℓ
  set α : ℝ := alphaHyp w θ φm ψm
  set β : ℝ := betaHyp w θ φp ψp
  set γ : ℝ := gammaHyp w θ φm ψm
  set δ : ℝ := deltaHyp w θ φp ψp
  set Q := xxzTransform Lm (L := L) (q : ℂ)
  have hq : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (asepQ_ne_zero hr hℓ)
  have hw0 : asepW r ℓ ≠ 0 := (asepW_pos hr hℓ).ne'
  have hshφm : Real.sinh φm ≠ 0 := fun h ↦ hφm (by
    rw [Real.sinh_eq] at h
    have heq : Real.exp φm = Real.exp (-φm) := by linarith
    linarith [Real.exp_injective heq])
  have hshφp : Real.sinh φp ≠ 0 := fun h ↦ hφp (by
    rw [Real.sinh_eq] at h
    have heq : Real.exp φp = Real.exp (-φp) := by linarith
    linarith [Real.exp_injective heq])
  have hcm : Real.cosh ψm ≠ 0 := (Real.cosh_pos ψm).ne'
  have hcp : Real.cosh ψp ≠ 0 := (Real.cosh_pos ψp).ne'
  have hrq : (r : ℂ) * (q : ℂ)⁻¹ = (w : ℂ) := by
    have h1 : r * q⁻¹ = w := by
      have hmul : q * w = r := asepQ_mul_asepW hr.le hℓ
      have hq0 : q ≠ 0 := asepQ_ne_zero hr hℓ
      calc
        r * q⁻¹ = (q * w) * q⁻¹ := by rw [hmul]
        _ = w := by field_simp
    exact_mod_cast h1
  have hℓq : (ℓ : ℂ) * (q : ℂ) = (w : ℂ) := by
    have h1 : ℓ * q = w := by
      have hdiv : w / q = ℓ := asepW_div_asepQ hr hℓ.le
      have hq0 : q ≠ 0 := asepQ_ne_zero hr hℓ
      rw [← hdiv]; field_simp
    exact_mod_cast h1
  rw [asepHamiltonianC_eq_pauli]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.neg_mul, Matrix.mul_neg,
    Matrix.add_mul, Matrix.mul_add, Matrix.sum_mul, Matrix.mul_sum,
    Matrix.smul_mul, Matrix.mul_smul]
  have hbulk_term : ∀ k : Fin L,
      Q⁻¹ *
          (if hk : k.val + 1 < L then
            (r : ℂ) • (localOp k pauliPlus * localOp ⟨k.val + 1, hk⟩ pauliMinus -
                localOp k (numOp (R := ℂ)) * localOp ⟨k.val + 1, hk⟩ (vacOp (R := ℂ))) +
              (ℓ : ℂ) • (localOp k pauliMinus * localOp ⟨k.val + 1, hk⟩ pauliPlus -
                localOp k (vacOp (R := ℂ)) * localOp ⟨k.val + 1, hk⟩ (numOp (R := ℂ)))
          else 0) * Q =
        if hk : k.val + 1 < L then
          (w / 2 : ℂ) • (localOp k pauliX * localOp ⟨k.val + 1, hk⟩ pauliX +
              localOp k pauliY * localOp ⟨k.val + 1, hk⟩ pauliY) -
            (((r + ℓ : ℝ) : ℂ) / 4) • ((1 : Matrix (SpinConfig L) (SpinConfig L) ℂ) -
              localOp k pauliZ * localOp ⟨k.val + 1, hk⟩ pauliZ) -
            (((r - ℓ : ℝ) : ℂ) / 4) • (localOp ⟨k.val + 1, hk⟩ pauliZ - localOp k pauliZ)
        else 0 := by
    intro k
    by_cases hk : k.val + 1 < L
    · rw [dite_eq_left hk, dite_eq_left hk]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.smul_mul, Matrix.mul_smul]
      rw [inv_xxzTransform_bond_pm Lm hq k hk, inv_xxzTransform_bond_mp Lm hq k hk,
        inv_xxzTransform_bond_nv Lm hq k hk, inv_xxzTransform_bond_vn Lm hq k hk,
        smul_sub, smul_sub, smul_smul, hrq, smul_smul, hℓq, pauliX_bond_add_pauliY_bond k hk]
      have hdiag := bond_numVac_comb (L := L) (r : ℂ) (ℓ : ℂ) k hk
      have hcomm : (w : ℂ) • (localOp k pauliPlus * localOp ⟨k.val + 1, hk⟩ pauliMinus) +
          (w : ℂ) • (localOp k pauliMinus * localOp ⟨k.val + 1, hk⟩ pauliPlus) =
            (w / 2 : ℂ) • ((2 : ℂ) •
              (localOp k pauliPlus * localOp ⟨k.val + 1, hk⟩ pauliMinus +
                localOp k pauliMinus * localOp ⟨k.val + 1, hk⟩ pauliPlus)) := by
        rw [smul_smul, show (w / 2 : ℂ) * 2 = (w : ℂ) by ring, smul_add]
      have haddc : ((r : ℂ) + (ℓ : ℂ)) / 4 = (((r + ℓ : ℝ) : ℂ) / 4) := by push_cast; rfl
      have hsubc : ((r : ℂ) - (ℓ : ℂ)) / 4 = (((r - ℓ : ℝ) : ℂ) / 4) := by push_cast; rfl
      calc
        (w : ℂ) • (localOp k pauliPlus * localOp ⟨k.val + 1, hk⟩ pauliMinus) -
              (r : ℂ) • (localOp k (numOp (R := ℂ)) * localOp ⟨k.val + 1, hk⟩ (vacOp (R := ℂ))) +
            ((w : ℂ) • (localOp k pauliMinus * localOp ⟨k.val + 1, hk⟩ pauliPlus) -
              (ℓ : ℂ) • (localOp k (vacOp (R := ℂ)) * localOp ⟨k.val + 1, hk⟩ (numOp (R := ℂ))))
            = ((w : ℂ) • (localOp k pauliPlus * localOp ⟨k.val + 1, hk⟩ pauliMinus) +
                (w : ℂ) • (localOp k pauliMinus * localOp ⟨k.val + 1, hk⟩ pauliPlus)) -
              ((r : ℂ) • (localOp k (numOp (R := ℂ)) * localOp ⟨k.val + 1, hk⟩ (vacOp (R := ℂ))) +
                (ℓ : ℂ) • (localOp k (vacOp (R := ℂ)) *
                  localOp ⟨k.val + 1, hk⟩ (numOp (R := ℂ)))) := by abel
        _ = (w / 2 : ℂ) • ((2 : ℂ) •
              (localOp k pauliPlus * localOp ⟨k.val + 1, hk⟩ pauliMinus +
                localOp k pauliMinus * localOp ⟨k.val + 1, hk⟩ pauliPlus)) -
            ((((r : ℂ) + (ℓ : ℂ)) / 4) • ((1 : Matrix (SpinConfig L) (SpinConfig L) ℂ) -
                localOp k pauliZ * localOp ⟨k.val + 1, hk⟩ pauliZ) +
              (((r : ℂ) - (ℓ : ℂ)) / 4) • (localOp ⟨k.val + 1, hk⟩ pauliZ - localOp k pauliZ)) := by
            rw [hcomm, hdiag]
        _ = _ := by
            rw [haddc, hsubc]
            abel
    · simp [hk]
  have hbulk_sum :
      (∑ k : Fin L, Q⁻¹ *
          (if hk : k.val + 1 < L then
            (r : ℂ) • (localOp k pauliPlus * localOp ⟨k.val + 1, hk⟩ pauliMinus -
                localOp k (numOp (R := ℂ)) * localOp ⟨k.val + 1, hk⟩ (vacOp (R := ℂ))) +
              (ℓ : ℂ) • (localOp k pauliMinus * localOp ⟨k.val + 1, hk⟩ pauliPlus -
                localOp k (vacOp (R := ℂ)) * localOp ⟨k.val + 1, hk⟩ (numOp (R := ℂ)))
          else 0) * Q) =
        (w / 2 : ℂ) • (∑ k : Fin L, if hk : k.val + 1 < L then
            localOp k pauliX * localOp ⟨k.val + 1, hk⟩ pauliX +
              localOp k pauliY * localOp ⟨k.val + 1, hk⟩ pauliY +
              (Real.cosh θ : ℂ) • (localOp k pauliZ * localOp ⟨k.val + 1, hk⟩ pauliZ)
          else 0) -
          ((((L : ℝ) - 1) * (w / 2 * Real.cosh θ) : ℝ) : ℂ) •
            (1 : Matrix (SpinConfig L) (SpinConfig L) ℂ) -
          ((w / 2 * Real.sinh θ : ℝ) : ℂ) •
            (localOp ⟨L - 1, hL1lt⟩ pauliZ - localOp ⟨0, h0lt⟩ pauliZ) := by
    have hrℓ_add : ((r + ℓ : ℝ) : ℂ) / 4 = (((w / 2) * Real.cosh θ : ℝ) : ℂ) := by
      exact_mod_cast (real_cosh_asepTheta hr hℓ).symm
    have hrℓ_sub : ((r - ℓ : ℝ) : ℂ) / 4 = (((w / 2) * Real.sinh θ : ℝ) : ℂ) := by
      have h1 : (r - ℓ) / 4 = (w / 2) * Real.sinh θ := by
        linarith [two_mul_asepW_mul_sinh_asepTheta hr hℓ]
      exact_mod_cast h1
    have hsplit_sum :
        (∑ k : Fin L, if hk : k.val + 1 < L then
            (w / 2 : ℂ) • (localOp k pauliX * localOp ⟨k.val + 1, hk⟩ pauliX +
                localOp k pauliY * localOp ⟨k.val + 1, hk⟩ pauliY) -
              (((r + ℓ : ℝ) : ℂ) / 4) • ((1 : Matrix (SpinConfig L) (SpinConfig L) ℂ) -
                localOp k pauliZ * localOp ⟨k.val + 1, hk⟩ pauliZ) -
              (((r - ℓ : ℝ) : ℂ) / 4) • (localOp ⟨k.val + 1, hk⟩ pauliZ - localOp k pauliZ)
          else 0) =
          (w / 2 : ℂ) • (∑ k : Fin L, if hk : k.val + 1 < L then
              localOp k pauliX * localOp ⟨k.val + 1, hk⟩ pauliX +
                localOp k pauliY * localOp ⟨k.val + 1, hk⟩ pauliY +
                (Real.cosh θ : ℂ) • (localOp k pauliZ * localOp ⟨k.val + 1, hk⟩ pauliZ)
            else 0) -
          (((w / 2) * Real.cosh θ : ℝ) : ℂ) •
            (∑ k : Fin L, if _hk : k.val + 1 < L then
              (1 : Matrix (SpinConfig L) (SpinConfig L) ℂ) else 0) -
          (((w / 2) * Real.sinh θ : ℝ) : ℂ) •
            (∑ k : Fin L, if hk : k.val + 1 < L then
              localOp ⟨k.val + 1, hk⟩ pauliZ - localOp k pauliZ else 0) := by
      rw [Finset.smul_sum, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hk : k.val + 1 < L
      · simp only [hk, dite_true, hrℓ_add, hrℓ_sub, smul_add, smul_sub, smul_smul]
        rw [show ((w / 2 : ℂ) * (Real.cosh θ : ℂ)) = ((w / 2 * Real.cosh θ : ℝ) : ℂ) by
          push_cast; rfl]
        abel
      · simp [hk]
    simp_rw [hbulk_term]
    rw [hsplit_sum, sum_if_succ_const hL2, sum_localOp_diff_succ hL2, smul_smul]
    have hL1c : ((w / 2 * Real.cosh θ : ℝ) : ℂ) * ((L - 1 : ℕ) : ℂ) =
        (((L : ℝ) - 1) * (w / 2 * Real.cosh θ) : ℝ) := by
      have hsub : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by
        have h1L : 1 ≤ L := by omega
        rw [Nat.cast_sub h1L, Nat.cast_one]
      have hreal : (w / 2 * Real.cosh θ) * ((L - 1 : ℕ) : ℝ) =
          ((L : ℝ) - 1) * (w / 2 * Real.cosh θ) := by
        rw [hsub]; ring
      exact_mod_cast hreal
    rw [hL1c]
  have hL0conj :
      Q⁻¹ * ((α : ℂ) • (localOp ⟨0, h0lt⟩ pauliMinus -
            localOp ⟨0, h0lt⟩ (vacOp (R := ℂ))) +
          (γ : ℂ) • (localOp ⟨0, h0lt⟩ pauliPlus -
            localOp ⟨0, h0lt⟩ (numOp (R := ℂ)))) * Q =
        (w / 2 : ℂ) • (((Real.sinh θ / (Real.sinh φm * Real.cosh ψm) : ℝ) : ℂ) •
          ((Real.exp (-thetaM θ φm ψm Lm) : ℂ) • localOp ⟨0, h0lt⟩ pauliMinus +
            (Real.exp (thetaM θ φm ψm Lm) : ℂ) • localOp ⟨0, h0lt⟩ pauliPlus +
            ((Real.sinh ψm * Real.cosh φm : ℝ) : ℂ) • localOp ⟨0, h0lt⟩ pauliZ)) -
          (((α + γ) / 2 : ℝ) : ℂ) • (1 : Matrix (SpinConfig L) (SpinConfig L) ℂ) -
          ((w / 2 * Real.sinh θ : ℝ) : ℂ) • localOp ⟨0, h0lt⟩ pauliZ := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.smul_mul, Matrix.mul_smul]
    rw [inv_xxzTransform_mul_localOp_pauliMinus Lm hq ⟨0, h0lt⟩,
      inv_xxzTransform_mul_localOp_vacOp Lm hq ⟨0, h0lt⟩,
      inv_xxzTransform_mul_localOp_pauliPlus Lm hq ⟨0, h0lt⟩,
      inv_xxzTransform_mul_localOp_numOp Lm hq ⟨0, h0lt⟩]
    simp only [Int.ofNat_zero, add_zero]
    rw [smul_sub, smul_sub, smul_smul, smul_smul, complex_ofReal_asepQ_zpow hr hℓ (-Lm),
      Int.cast_neg, complex_ofReal_asepQ_zpow hr hℓ Lm]
    have hαc : α * Real.exp (-(Lm : ℝ) * θ) =
        (w / 2) * (Real.sinh θ / (Real.sinh φm * Real.cosh ψm)) *
          Real.exp (-thetaM θ φm ψm Lm) := by
      dsimp only [α]
      rw [alphaHyp_def, thetaM_def]
      calc
        w / 2 * Real.sinh θ * Real.exp (φm - ψm) / (Real.sinh φm * Real.cosh ψm) *
            Real.exp (-(Lm : ℝ) * θ)
            = w / 2 * (Real.sinh θ / (Real.sinh φm * Real.cosh ψm)) *
                (Real.exp (φm - ψm) * Real.exp (-(Lm : ℝ) * θ)) := by ring
        _ = _ := by rw [← Real.exp_add]; congr 2; ring
    have hγc : γ * Real.exp ((Lm : ℝ) * θ) =
        (w / 2) * (Real.sinh θ / (Real.sinh φm * Real.cosh ψm)) *
          Real.exp (thetaM θ φm ψm Lm) := by
      dsimp only [γ]
      rw [gammaHyp_def, thetaM_def]
      calc
        w / 2 * Real.sinh θ * Real.exp (ψm - φm) / (Real.sinh φm * Real.cosh ψm) *
            Real.exp ((Lm : ℝ) * θ)
            = w / 2 * (Real.sinh θ / (Real.sinh φm * Real.cosh ψm)) *
                (Real.exp (ψm - φm) * Real.exp ((Lm : ℝ) * θ)) := by ring
        _ = _ := by rw [← Real.exp_add]; congr 2; ring
    have hzc : (w / 2) * (Real.sinh θ / (Real.sinh φm * Real.cosh ψm)) *
        (Real.sinh ψm * Real.cosh φm) - (w / 2) * Real.sinh θ = -(α - γ) / 2 := by
      dsimp only [α, γ]
      rw [alphaHyp_def, gammaHyp_def]
      have hnum : Real.sinh ψm * Real.cosh φm - Real.sinh φm * Real.cosh ψm =
          (Real.exp (ψm - φm) - Real.exp (φm - ψm)) / 2 := by
        calc
          Real.sinh ψm * Real.cosh φm - Real.sinh φm * Real.cosh ψm
              = Real.sinh (ψm - φm) := by rw [Real.sinh_sub]; ring
          _ = (Real.exp (ψm - φm) - Real.exp (φm - ψm)) / 2 := by
              rw [Real.sinh_eq, neg_sub]
      calc
        (w / 2) * (Real.sinh θ / (Real.sinh φm * Real.cosh ψm)) *
              (Real.sinh ψm * Real.cosh φm) - (w / 2) * Real.sinh θ
            = (w / 2) * (Real.sinh θ / (Real.sinh φm * Real.cosh ψm)) *
                (Real.sinh ψm * Real.cosh φm - Real.sinh φm * Real.cosh ψm) := by
              field_simp
        _ = (w / 2) * (Real.sinh θ / (Real.sinh φm * Real.cosh ψm)) *
              ((Real.exp (ψm - φm) - Real.exp (φm - ψm)) / 2) := by rw [hnum]
        _ = -(w / 2 * Real.sinh θ * Real.exp (φm - ψm) / (Real.sinh φm * Real.cosh ψm) -
              w / 2 * Real.sinh θ * Real.exp (ψm - φm) / (Real.sinh φm * Real.cosh ψm)) / 2 := by
            ring
    have hvac := site_vacNum_comb (L := L) (α : ℂ) (γ : ℂ) ⟨0, h0lt⟩
    have hre1 : ((α : ℂ) * (Real.exp (-(Lm : ℝ) * θ) : ℂ)) =
        (w / 2 : ℂ) * ((Real.sinh θ / (Real.sinh φm * Real.cosh ψm) : ℝ) : ℂ) *
          (Real.exp (-thetaM θ φm ψm Lm) : ℂ) := by
      exact_mod_cast hαc
    have hre2 : ((γ : ℂ) * (Real.exp ((Lm : ℝ) * θ) : ℂ)) =
        (w / 2 : ℂ) * ((Real.sinh θ / (Real.sinh φm * Real.cosh ψm) : ℝ) : ℂ) *
          (Real.exp (thetaM θ φm ψm Lm) : ℂ) := by
      exact_mod_cast hγc
    have hsumc : ((α : ℂ) + (γ : ℂ)) / 2 = (((α + γ) / 2 : ℝ) : ℂ) := by push_cast; rfl
    have hdiffc : ((α : ℂ) - (γ : ℂ)) / 2 = (((α - γ) / 2 : ℝ) : ℂ) := by push_cast; rfl
    have hre3 : ((((α - γ : ℝ) / 2 : ℝ) : ℂ)) =
        -((w / 2 : ℂ) * ((Real.sinh θ / (Real.sinh φm * Real.cosh ψm) : ℝ) : ℂ) *
            ((Real.sinh ψm * Real.cosh φm : ℝ) : ℂ) - ((w / 2 * Real.sinh θ : ℝ) : ℂ)) := by
      exact_mod_cast (by linarith : (α - γ) / 2 = -((w / 2) * (Real.sinh θ / (Real.sinh φm *
        Real.cosh ψm)) * (Real.sinh ψm * Real.cosh φm) - (w / 2) * Real.sinh θ))
    calc
      ((α : ℂ) * (Real.exp (-(Lm : ℝ) * θ) : ℂ)) • localOp ⟨0, h0lt⟩ pauliMinus -
            (α : ℂ) • localOp ⟨0, h0lt⟩ (vacOp (R := ℂ)) +
          (((γ : ℂ) * (Real.exp ((Lm : ℝ) * θ) : ℂ)) • localOp ⟨0, h0lt⟩ pauliPlus -
            (γ : ℂ) • localOp ⟨0, h0lt⟩ (numOp (R := ℂ)))
          = ((α : ℂ) * (Real.exp (-(Lm : ℝ) * θ) : ℂ)) • localOp ⟨0, h0lt⟩ pauliMinus +
              ((γ : ℂ) * (Real.exp ((Lm : ℝ) * θ) : ℂ)) • localOp ⟨0, h0lt⟩ pauliPlus -
              ((α : ℂ) • localOp ⟨0, h0lt⟩ (vacOp (R := ℂ)) +
                (γ : ℂ) • localOp ⟨0, h0lt⟩ (numOp (R := ℂ))) := by abel
      _ = (w / 2 : ℂ) • (((Real.sinh θ / (Real.sinh φm * Real.cosh ψm) : ℝ) : ℂ) •
            ((Real.exp (-thetaM θ φm ψm Lm) : ℂ) • localOp ⟨0, h0lt⟩ pauliMinus +
              (Real.exp (thetaM θ φm ψm Lm) : ℂ) • localOp ⟨0, h0lt⟩ pauliPlus +
              ((Real.sinh ψm * Real.cosh φm : ℝ) : ℂ) • localOp ⟨0, h0lt⟩ pauliZ)) -
            (((α + γ) / 2 : ℝ) : ℂ) • (1 : Matrix (SpinConfig L) (SpinConfig L) ℂ) -
            ((w / 2 * Real.sinh θ : ℝ) : ℂ) • localOp ⟨0, h0lt⟩ pauliZ := by
          rw [hvac, hre1, hre2, hsumc, hdiffc, hre3]
          simp only [smul_add, smul_smul, mul_assoc]
          module
  have hLlastconj :
      Q⁻¹ * ((δ : ℂ) • (localOp ⟨L - 1, hL1lt⟩ pauliMinus -
            localOp ⟨L - 1, hL1lt⟩ (vacOp (R := ℂ))) +
          (β : ℂ) • (localOp ⟨L - 1, hL1lt⟩ pauliPlus -
            localOp ⟨L - 1, hL1lt⟩ (numOp (R := ℂ)))) * Q =
        (w / 2 : ℂ) • (((Real.sinh θ / (Real.sinh φp * Real.cosh ψp) : ℝ) : ℂ) •
          ((Real.exp (-thetaP θ φp ψp Lp) : ℂ) • localOp ⟨L - 1, hL1lt⟩ pauliMinus +
            (Real.exp (thetaP θ φp ψp Lp) : ℂ) • localOp ⟨L - 1, hL1lt⟩ pauliPlus -
            ((Real.sinh ψp * Real.cosh φp : ℝ) : ℂ) • localOp ⟨L - 1, hL1lt⟩ pauliZ)) -
          (((δ + β) / 2 : ℝ) : ℂ) • (1 : Matrix (SpinConfig L) (SpinConfig L) ℂ) +
          ((w / 2 * Real.sinh θ : ℝ) : ℂ) • localOp ⟨L - 1, hL1lt⟩ pauliZ := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.smul_mul, Matrix.mul_smul]
    rw [inv_xxzTransform_mul_localOp_pauliMinus Lm hq ⟨L - 1, hL1lt⟩,
      inv_xxzTransform_mul_localOp_vacOp Lm hq ⟨L - 1, hL1lt⟩,
      inv_xxzTransform_mul_localOp_pauliPlus Lm hq ⟨L - 1, hL1lt⟩,
      inv_xxzTransform_mul_localOp_numOp Lm hq ⟨L - 1, hL1lt⟩]
    have hLp : Lm + ((L - 1 : ℕ) : ℤ) = Lp := by omega
    dsimp only
    rw [hLp, smul_sub, smul_sub, smul_smul, smul_smul,
      complex_ofReal_asepQ_zpow hr hℓ (-Lp), Int.cast_neg, complex_ofReal_asepQ_zpow hr hℓ Lp]
    have hδc : δ * Real.exp (-(Lp : ℝ) * θ) =
        (w / 2) * (Real.sinh θ / (Real.sinh φp * Real.cosh ψp)) *
          Real.exp (-thetaP θ φp ψp Lp) := by
      dsimp only [δ]
      rw [deltaHyp_def, thetaP_def]
      calc
        w / 2 * Real.sinh θ * Real.exp (-φp + ψp) / (Real.sinh φp * Real.cosh ψp) *
            Real.exp (-(Lp : ℝ) * θ)
            = w / 2 * (Real.sinh θ / (Real.sinh φp * Real.cosh ψp)) *
                (Real.exp (-φp + ψp) * Real.exp (-(Lp : ℝ) * θ)) := by ring
        _ = _ := by rw [← Real.exp_add]; congr 2; ring
    have hβc : β * Real.exp ((Lp : ℝ) * θ) =
        (w / 2) * (Real.sinh θ / (Real.sinh φp * Real.cosh ψp)) *
          Real.exp (thetaP θ φp ψp Lp) := by
      dsimp only [β]
      rw [betaHyp_def, thetaP_def]
      calc
        w / 2 * Real.sinh θ * Real.exp (φp - ψp) / (Real.sinh φp * Real.cosh ψp) *
            Real.exp ((Lp : ℝ) * θ)
            = w / 2 * (Real.sinh θ / (Real.sinh φp * Real.cosh ψp)) *
                (Real.exp (φp - ψp) * Real.exp ((Lp : ℝ) * θ)) := by ring
        _ = _ := by rw [← Real.exp_add]; congr 2; ring
    have hzc : -((w / 2) * (Real.sinh θ / (Real.sinh φp * Real.cosh ψp)) *
        (Real.sinh ψp * Real.cosh φp)) + (w / 2) * Real.sinh θ = -(δ - β) / 2 := by
      dsimp only [δ, β]
      rw [deltaHyp_def, betaHyp_def]
      have hnum : Real.sinh φp * Real.cosh ψp - Real.sinh ψp * Real.cosh φp =
          (Real.exp (φp - ψp) - Real.exp (-φp + ψp)) / 2 := by
        calc
          Real.sinh φp * Real.cosh ψp - Real.sinh ψp * Real.cosh φp
              = Real.sinh (φp - ψp) := by rw [Real.sinh_sub]; ring
          _ = (Real.exp (φp - ψp) - Real.exp (-φp + ψp)) / 2 := by
              rw [Real.sinh_eq, neg_sub]
              rw [show ψp - φp = -φp + ψp by ring]
      calc
        -((w / 2) * (Real.sinh θ / (Real.sinh φp * Real.cosh ψp)) *
              (Real.sinh ψp * Real.cosh φp)) + (w / 2) * Real.sinh θ
            = (w / 2) * (Real.sinh θ / (Real.sinh φp * Real.cosh ψp)) *
                (Real.sinh φp * Real.cosh ψp - Real.sinh ψp * Real.cosh φp) := by
              field_simp; ring
        _ = (w / 2) * (Real.sinh θ / (Real.sinh φp * Real.cosh ψp)) *
              ((Real.exp (φp - ψp) - Real.exp (-φp + ψp)) / 2) := by rw [hnum]
        _ = -(w / 2 * Real.sinh θ * Real.exp (-φp + ψp) / (Real.sinh φp * Real.cosh ψp) -
              w / 2 * Real.sinh θ * Real.exp (φp - ψp) / (Real.sinh φp * Real.cosh ψp)) / 2 := by
            ring
    have hvac := site_vacNum_comb (L := L) (δ : ℂ) (β : ℂ) ⟨L - 1, hL1lt⟩
    have hre1 : ((δ : ℂ) * (Real.exp (-(Lp : ℝ) * θ) : ℂ)) =
        (w / 2 : ℂ) * ((Real.sinh θ / (Real.sinh φp * Real.cosh ψp) : ℝ) : ℂ) *
          (Real.exp (-thetaP θ φp ψp Lp) : ℂ) := by
      exact_mod_cast hδc
    have hre2 : ((β : ℂ) * (Real.exp ((Lp : ℝ) * θ) : ℂ)) =
        (w / 2 : ℂ) * ((Real.sinh θ / (Real.sinh φp * Real.cosh ψp) : ℝ) : ℂ) *
          (Real.exp (thetaP θ φp ψp Lp) : ℂ) := by
      exact_mod_cast hβc
    have hsumc : ((δ : ℂ) + (β : ℂ)) / 2 = (((δ + β) / 2 : ℝ) : ℂ) := by push_cast; rfl
    have hdiffc : ((δ : ℂ) - (β : ℂ)) / 2 = (((δ - β) / 2 : ℝ) : ℂ) := by push_cast; rfl
    have hre3 : ((((δ - β : ℝ) / 2 : ℝ) : ℂ)) =
        (w / 2 : ℂ) * ((Real.sinh θ / (Real.sinh φp * Real.cosh ψp) : ℝ) : ℂ) *
            ((Real.sinh ψp * Real.cosh φp : ℝ) : ℂ) - ((w / 2 * Real.sinh θ : ℝ) : ℂ) := by
      exact_mod_cast (by linarith : (δ - β) / 2 =
        (w / 2) * (Real.sinh θ / (Real.sinh φp * Real.cosh ψp)) *
          (Real.sinh ψp * Real.cosh φp) - (w / 2) * Real.sinh θ)
    calc
      ((δ : ℂ) * (Real.exp (-(Lp : ℝ) * θ) : ℂ)) • localOp ⟨L - 1, hL1lt⟩ pauliMinus -
            (δ : ℂ) • localOp ⟨L - 1, hL1lt⟩ (vacOp (R := ℂ)) +
          (((β : ℂ) * (Real.exp ((Lp : ℝ) * θ) : ℂ)) • localOp ⟨L - 1, hL1lt⟩ pauliPlus -
            (β : ℂ) • localOp ⟨L - 1, hL1lt⟩ (numOp (R := ℂ)))
          = ((δ : ℂ) * (Real.exp (-(Lp : ℝ) * θ) : ℂ)) • localOp ⟨L - 1, hL1lt⟩ pauliMinus +
              ((β : ℂ) * (Real.exp ((Lp : ℝ) * θ) : ℂ)) • localOp ⟨L - 1, hL1lt⟩ pauliPlus -
              ((δ : ℂ) • localOp ⟨L - 1, hL1lt⟩ (vacOp (R := ℂ)) +
                (β : ℂ) • localOp ⟨L - 1, hL1lt⟩ (numOp (R := ℂ))) := by abel
      _ = (w / 2 : ℂ) • (((Real.sinh θ / (Real.sinh φp * Real.cosh ψp) : ℝ) : ℂ) •
            ((Real.exp (-thetaP θ φp ψp Lp) : ℂ) • localOp ⟨L - 1, hL1lt⟩ pauliMinus +
              (Real.exp (thetaP θ φp ψp Lp) : ℂ) • localOp ⟨L - 1, hL1lt⟩ pauliPlus -
              ((Real.sinh ψp * Real.cosh φp : ℝ) : ℂ) • localOp ⟨L - 1, hL1lt⟩ pauliZ)) -
            (((δ + β) / 2 : ℝ) : ℂ) • (1 : Matrix (SpinConfig L) (SpinConfig L) ℂ) +
            ((w / 2 * Real.sinh θ : ℝ) : ℂ) • localOp ⟨L - 1, hL1lt⟩ pauliZ := by
          rw [hvac, hre1, hre2, hsumc, hdiffc, hre3]
          simp only [smul_add, smul_sub, smul_smul, mul_assoc]
          module
  have hE0 :
      (((L : ℝ) - 1) * (w / 2 * Real.cosh θ) + (α + γ) / 2 + (δ + β) / 2 : ℝ) =
        (w / 2) * xxzE0 L r ℓ α β γ δ := by
    dsimp only [w, θ]
    rw [xxzE0_def]
    field_simp [hw0]
    ring
  have hL0rest : Q⁻¹ * ((α : ℂ) • (localOp ⟨0, h0lt⟩ pauliMinus -
      localOp ⟨0, h0lt⟩ (vacOp (R := ℂ))) +
      (γ : ℂ) • (localOp ⟨0, h0lt⟩ pauliPlus - localOp ⟨0, h0lt⟩ (numOp (R := ℂ))) +
      (δ : ℂ) • (localOp ⟨L - 1, hL1lt⟩ pauliMinus -
        localOp ⟨L - 1, hL1lt⟩ (vacOp (R := ℂ))) +
      (β : ℂ) • (localOp ⟨L - 1, hL1lt⟩ pauliPlus -
        localOp ⟨L - 1, hL1lt⟩ (numOp (R := ℂ)))) * Q =
      Q⁻¹ * ((α : ℂ) • (localOp ⟨0, h0lt⟩ pauliMinus -
        localOp ⟨0, h0lt⟩ (vacOp (R := ℂ))) +
        (γ : ℂ) • (localOp ⟨0, h0lt⟩ pauliPlus - localOp ⟨0, h0lt⟩ (numOp (R := ℂ)))) * Q +
      Q⁻¹ * ((δ : ℂ) • (localOp ⟨L - 1, hL1lt⟩ pauliMinus -
        localOp ⟨L - 1, hL1lt⟩ (vacOp (R := ℂ))) +
        (β : ℂ) • (localOp ⟨L - 1, hL1lt⟩ pauliPlus -
          localOp ⟨L - 1, hL1lt⟩ (numOp (R := ℂ)))) * Q := by
    simp only [Matrix.add_mul, Matrix.mul_add, add_assoc]
  rw [add_assoc _ _ ((δ : ℂ) • _), add_assoc _ _ ((β : ℂ) • _)]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.smul_mul, Matrix.mul_smul] at hL0rest ⊢
  have hcombine :
      -(∑ x : Fin L, Q⁻¹ * (if hk : x.val + 1 < L then
            (r : ℂ) • (localOp x pauliPlus * localOp ⟨x.val + 1, hk⟩ pauliMinus -
                localOp x (numOp (R := ℂ)) * localOp ⟨x.val + 1, hk⟩ (vacOp (R := ℂ))) +
              (ℓ : ℂ) • (localOp x pauliMinus * localOp ⟨x.val + 1, hk⟩ pauliPlus -
                localOp x (vacOp (R := ℂ)) * localOp ⟨x.val + 1, hk⟩ (numOp (R := ℂ)))
          else 0) * Q) -
        (Q⁻¹ * ((α : ℂ) • (localOp ⟨0, h0lt⟩ pauliMinus -
          localOp ⟨0, h0lt⟩ (vacOp (R := ℂ)))) * Q +
        Q⁻¹ * ((γ : ℂ) • (localOp ⟨0, h0lt⟩ pauliPlus -
          localOp ⟨0, h0lt⟩ (numOp (R := ℂ)))) * Q +
        (Q⁻¹ * ((δ : ℂ) • (localOp ⟨L - 1, hL1lt⟩ pauliMinus -
          localOp ⟨L - 1, hL1lt⟩ (vacOp (R := ℂ)))) * Q +
        Q⁻¹ * ((β : ℂ) • (localOp ⟨L - 1, hL1lt⟩ pauliPlus -
          localOp ⟨L - 1, hL1lt⟩ (numOp (R := ℂ)))) * Q)) =
      xxzHamiltonian hL2 w θ (xxzE0 L r ℓ α β γ δ) φm ψm φp ψp
        (thetaM θ φm ψm Lm) (thetaP θ φp ψp Lp) := by
    rw [hbulk_sum]
    have hL0' : Q⁻¹ * ((α : ℂ) • (localOp ⟨0, h0lt⟩ pauliMinus -
          localOp ⟨0, h0lt⟩ (vacOp (R := ℂ)))) * Q +
        Q⁻¹ * ((γ : ℂ) • (localOp ⟨0, h0lt⟩ pauliPlus -
          localOp ⟨0, h0lt⟩ (numOp (R := ℂ)))) * Q =
        Q⁻¹ * ((α : ℂ) • (localOp ⟨0, h0lt⟩ pauliMinus -
            localOp ⟨0, h0lt⟩ (vacOp (R := ℂ))) +
          (γ : ℂ) • (localOp ⟨0, h0lt⟩ pauliPlus -
            localOp ⟨0, h0lt⟩ (numOp (R := ℂ)))) * Q := by
      simp [Matrix.add_mul, Matrix.mul_add]
    have hLp' : Q⁻¹ * ((δ : ℂ) • (localOp ⟨L - 1, hL1lt⟩ pauliMinus -
          localOp ⟨L - 1, hL1lt⟩ (vacOp (R := ℂ)))) * Q +
        Q⁻¹ * ((β : ℂ) • (localOp ⟨L - 1, hL1lt⟩ pauliPlus -
          localOp ⟨L - 1, hL1lt⟩ (numOp (R := ℂ)))) * Q =
        Q⁻¹ * ((δ : ℂ) • (localOp ⟨L - 1, hL1lt⟩ pauliMinus -
            localOp ⟨L - 1, hL1lt⟩ (vacOp (R := ℂ))) +
          (β : ℂ) • (localOp ⟨L - 1, hL1lt⟩ pauliPlus -
            localOp ⟨L - 1, hL1lt⟩ (numOp (R := ℂ)))) * Q := by
      simp [Matrix.add_mul, Matrix.mul_add]
    rw [hL0', hLp', hL0conj, hLlastconj, xxzHamiltonian_def]
    have hE0C : ((((L : ℝ) - 1) * (w / 2 * Real.cosh θ) + (α + γ) / 2 + (δ + β) / 2 : ℝ) : ℂ) =
        (w / 2 : ℂ) * (xxzE0 L r ℓ α β γ δ : ℂ) := by exact_mod_cast hE0
    have hzsmul :
        ((w / 2 * Real.sinh θ : ℝ) : ℂ) •
            (localOp ⟨L - 1, hL1lt⟩ pauliZ - localOp ⟨0, h0lt⟩ pauliZ) =
          ((w / 2 * Real.sinh θ : ℝ) : ℂ) • localOp ⟨L - 1, hL1lt⟩ pauliZ -
            ((w / 2 * Real.sinh θ : ℝ) : ℂ) • localOp ⟨0, h0lt⟩ pauliZ :=
      smul_sub _ _ _
    have h1comb :
        ((((L : ℝ) - 1) * (w / 2 * Real.cosh θ) : ℝ) : ℂ) •
            (1 : Matrix (SpinConfig L) (SpinConfig L) ℂ) +
          (((α + γ) / 2 : ℝ) : ℂ) • (1 : Matrix (SpinConfig L) (SpinConfig L) ℂ) +
          (((δ + β) / 2 : ℝ) : ℂ) • (1 : Matrix (SpinConfig L) (SpinConfig L) ℂ) =
        (w / 2 : ℂ) • ((xxzE0 L r ℓ α β γ δ : ℂ) •
          (1 : Matrix (SpinConfig L) (SpinConfig L) ℂ)) := by
      rw [← add_smul, ← add_smul, smul_smul, ← hE0C]
      push_cast; rfl
    set S : Matrix (SpinConfig L) (SpinConfig L) ℂ :=
      ∑ k : Fin L, if hk : k.val + 1 < L then
        localOp k pauliX * localOp ⟨k.val + 1, hk⟩ pauliX +
          localOp k pauliY * localOp ⟨k.val + 1, hk⟩ pauliY +
          (Real.cosh θ : ℂ) • (localOp k pauliZ * localOp ⟨k.val + 1, hk⟩ pauliZ)
      else 0
    set Bm : Matrix (SpinConfig L) (SpinConfig L) ℂ :=
      ((Real.sinh θ / (Real.sinh φm * Real.cosh ψm) : ℝ) : ℂ) •
        ((Real.exp (-thetaM θ φm ψm Lm) : ℂ) • localOp ⟨0, h0lt⟩ pauliMinus +
          (Real.exp (thetaM θ φm ψm Lm) : ℂ) • localOp ⟨0, h0lt⟩ pauliPlus +
          ((Real.sinh ψm * Real.cosh φm : ℝ) : ℂ) • localOp ⟨0, h0lt⟩ pauliZ)
    set Bp : Matrix (SpinConfig L) (SpinConfig L) ℂ :=
      ((Real.sinh θ / (Real.sinh φp * Real.cosh ψp) : ℝ) : ℂ) •
        ((Real.exp (-thetaP θ φp ψp Lp) : ℂ) • localOp ⟨L - 1, hL1lt⟩ pauliMinus +
          (Real.exp (thetaP θ φp ψp Lp) : ℂ) • localOp ⟨L - 1, hL1lt⟩ pauliPlus -
          ((Real.sinh ψp * Real.cosh φp : ℝ) : ℂ) • localOp ⟨L - 1, hL1lt⟩ pauliZ)
    rw [hzsmul]
    simp only [smul_add, smul_sub]
    calc
      -((w / 2 : ℂ) • S -
          ((((L : ℝ) - 1) * (w / 2 * Real.cosh θ) : ℝ) : ℂ) •
            (1 : Matrix (SpinConfig L) (SpinConfig L) ℂ) -
          (((w / 2 * Real.sinh θ : ℝ) : ℂ) • localOp ⟨L - 1, hL1lt⟩ pauliZ -
            ((w / 2 * Real.sinh θ : ℝ) : ℂ) • localOp ⟨0, h0lt⟩ pauliZ)) -
        ((w / 2 : ℂ) • Bm -
            (((α + γ) / 2 : ℝ) : ℂ) • (1 : Matrix (SpinConfig L) (SpinConfig L) ℂ) -
            ((w / 2 * Real.sinh θ : ℝ) : ℂ) • localOp ⟨0, h0lt⟩ pauliZ +
          ((w / 2 : ℂ) • Bp -
            (((δ + β) / 2 : ℝ) : ℂ) • (1 : Matrix (SpinConfig L) (SpinConfig L) ℂ) +
            ((w / 2 * Real.sinh θ : ℝ) : ℂ) • localOp ⟨L - 1, hL1lt⟩ pauliZ))
          = -((w / 2 : ℂ) • S -
            (((((L : ℝ) - 1) * (w / 2 * Real.cosh θ) : ℝ) : ℂ) •
                (1 : Matrix (SpinConfig L) (SpinConfig L) ℂ) +
              (((α + γ) / 2 : ℝ) : ℂ) • (1 : Matrix (SpinConfig L) (SpinConfig L) ℂ) +
              (((δ + β) / 2 : ℝ) : ℂ) • (1 : Matrix (SpinConfig L) (SpinConfig L) ℂ)) +
            (w / 2 : ℂ) • Bm + (w / 2 : ℂ) • Bp) := by abel
      _ = _ := by rw [h1comb]
  simpa only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, Matrix.neg_mul,
    Matrix.mul_neg, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
    add_assoc] using hcombine

end XXZSimilarity

/-! ### 4. Appendix A upper product limit comparison -/

section AppendixAErratum

/-- Literal truncated matrix `\prod_{k=L_-}^{L_+-1} q^{k \hat{n}_k}` from Appendix A line 2516,
omitting the right boundary site `L_+`. -/
noncomputable def xxzTransformTrunc (Lm : ℤ) {L : ℕ} (q : ℂ) :
    Matrix (SpinConfig L) (SpinConfig L) ℂ :=
  Matrix.diagonal fun η ↦
    ∏ i : Fin L, if i.val + 1 < L then (if η i then q ^ (Lm + (i.val : ℤ)) else 1) else 1

/-- Definitional expansion of `Papers.arxiv_2211_02844.xxzTransformTrunc`. -/
lemma xxzTransformTrunc_def (Lm : ℤ) {L : ℕ} (q : ℂ) :
    xxzTransformTrunc Lm (L := L) q =
      Matrix.diagonal fun η ↦
        ∏ i : Fin L, if i.val + 1 < L then (if η i then q ^ (Lm + (i.val : ℤ)) else 1) else 1 :=
  rfl

private lemma real_sinh_pos {x : ℝ} (hx : 0 < x) : 0 < Real.sinh x := by
  rw [Real.sinh_eq]
  have h1 : 1 < Real.exp x := Real.one_lt_exp_iff.mpr hx
  have h2 : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  linarith

/-- Appendix A upper product limit witness: the truncated product `xxzTransformTrunc` with
upper limit `L_+ - 1` (line 2516) fails to transform `H` into `H^{XXZ}` whenever `r ≠ ℓ` (see
`Papers/arxiv_2211_02844/README.md` `## Formalization Notes`). -/
theorem erratum_xxzTransform_limit_counterexample :
    ∃ (Lm Lp : ℤ) (hLm : Lm < Lp) (r ℓ φm ψm φp ψp : ℝ),
      0 < r ∧ 0 < ℓ ∧ φm ≠ 0 ∧ φp ≠ 0 ∧
        0 < alphaHyp (asepW r ℓ) (asepTheta r ℓ) φm ψm ∧
        0 < gammaHyp (asepW r ℓ) (asepTheta r ℓ) φm ψm ∧
        0 < betaHyp (asepW r ℓ) (asepTheta r ℓ) φp ψp ∧
        0 < deltaHyp (asepW r ℓ) (asepTheta r ℓ) φp ψp ∧
        (xxzTransformTrunc Lm (L := latticeLen Lm Lp) (asepQ r ℓ : ℂ))⁻¹ *
            asepHamiltonianC (two_le_latticeLen_of_lt hLm) r ℓ
              (alphaHyp (asepW r ℓ) (asepTheta r ℓ) φm ψm)
              (betaHyp (asepW r ℓ) (asepTheta r ℓ) φp ψp)
              (gammaHyp (asepW r ℓ) (asepTheta r ℓ) φm ψm)
              (deltaHyp (asepW r ℓ) (asepTheta r ℓ) φp ψp) *
            xxzTransformTrunc Lm (L := latticeLen Lm Lp) (asepQ r ℓ : ℂ) ≠
          xxzHamiltonian (two_le_latticeLen_of_lt hLm) (asepW r ℓ) (asepTheta r ℓ)
            (xxzE0 (latticeLen Lm Lp) r ℓ
              (alphaHyp (asepW r ℓ) (asepTheta r ℓ) φm ψm)
              (betaHyp (asepW r ℓ) (asepTheta r ℓ) φp ψp)
              (gammaHyp (asepW r ℓ) (asepTheta r ℓ) φm ψm)
              (deltaHyp (asepW r ℓ) (asepTheta r ℓ) φp ψp))
            φm ψm φp ψp
            (thetaM (asepTheta r ℓ) φm ψm Lm)
            (thetaP (asepTheta r ℓ) φp ψp Lp) := by
  have hθ : 0 < asepTheta 4 1 := by
    rw [asepTheta_def]
    exact Real.log_pos ((one_lt_asepQ_iff (by norm_num)).mpr (by norm_num))
  have hw : asepW 4 1 = 2 := by
    rw [asepW_def, show (4 : ℝ) * 1 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hα : 0 < alphaHyp (asepW 4 1) (asepTheta 4 1) 1 0 := by
    rw [alphaHyp_pos_iff (asepW_pos (by norm_num) (by norm_num))]
    exact div_pos (real_sinh_pos hθ) (real_sinh_pos one_pos)
  have hγ := gammaHyp_pos_iff_alphaHyp_pos.mpr hα
  have hβ : 0 < betaHyp (asepW 4 1) (asepTheta 4 1) 1 1 := by
    rw [betaHyp_eq_alphaHyp, alphaHyp_pos_iff (asepW_pos (by norm_num) (by norm_num))]
    exact div_pos (real_sinh_pos hθ) (real_sinh_pos one_pos)
  have hδ : 0 < deltaHyp (asepW 4 1) (asepTheta 4 1) 1 1 := by
    rw [deltaHyp_eq_gammaHyp, gammaHyp_pos_iff_alphaHyp_pos, ← betaHyp_eq_alphaHyp]
    exact hβ
  refine ⟨0, 1, by omega, 4, 1, 1, 0, 1, 1,
    by norm_num, by norm_num, one_ne_zero, one_ne_zero, hα, hγ, hβ, hδ, ?_⟩
  have hLen : latticeLen 0 1 = 2 := by rw [latticeLen_def]; decide
  have htr : xxzTransformTrunc 0 (L := latticeLen 0 1) (asepQ 4 1 : ℂ) = 1 := by
    rw [xxzTransformTrunc_def]
    have hdiag : (fun η : SpinConfig (latticeLen 0 1) ↦
        ∏ i : Fin (latticeLen 0 1),
          if i.val + 1 < latticeLen 0 1 then
            (if η i then (asepQ 4 1 : ℂ) ^ (0 + (i.val : ℤ)) else 1)
          else 1) = fun _ ↦ 1 := by
      funext η
      refine Finset.prod_eq_one fun i _ ↦ ?_
      by_cases hi : i.val + 1 < latticeLen 0 1
      · have hi0 : i.val = 0 := by omega
        simp [hi0]
      · simp [hi]
    rw [hdiag, Matrix.diagonal_one]
  intro heq
  rw [htr, inv_one, Matrix.one_mul, Matrix.mul_one] at heq
  let η₀ : SpinConfig (latticeLen 0 1) := fun i ↦ decide (i.val = 1)
  let η₁ : SpinConfig (latticeLen 0 1) := fun i ↦ decide (i.val = 0)
  have hne : η₀ ≠ η₁ := fun h ↦ by
    have h0 := congr_fun h ⟨0, by rw [hLen]; omega⟩
    simp [η₀, η₁] at h0
  have h01_0 : η₀ ⟨0, by rw [hLen]; omega⟩ = false := by simp [η₀]
  have h01_1 : η₀ ⟨1, by rw [hLen]; omega⟩ = true := by simp [η₀]
  have h10_0 : η₁ ⟨0, by rw [hLen]; omega⟩ = true := by simp [η₁]
  have h10_1 : η₁ ⟨1, by rw [hLen]; omega⟩ = false := by simp [η₁]
  have hent := congr_fun (congr_fun heq η₀) η₁
  have hloc0 : ∀ A : Matrix Bool Bool ℂ, localOp ⟨0, by omega⟩ A η₀ η₁ = 0 := by
    intro A
    rw [localOp_apply, ite_eq_right]
    intro h
    have := h ⟨1, by rw [hLen]; omega⟩ (Fin.ext_iff.ne.mpr (by dsimp; omega))
    rw [h01_1, h10_1] at this
    exact Bool.noConfusion this
  have hlocL : ∀ A : Matrix Bool Bool ℂ,
      localOp ⟨latticeLen 0 1 - 1, by omega⟩ A η₀ η₁ = 0 := by
    intro A
    rw [localOp_apply, ite_eq_right]
    intro h
    have h0ne : (⟨0, by rw [hLen]; omega⟩ : Fin (latticeLen 0 1)) ≠
        ⟨latticeLen 0 1 - 1, by omega⟩ := Fin.ext_iff.ne.mpr (by dsimp; omega)
    have := h ⟨0, by rw [hLen]; omega⟩ h0ne
    rw [h01_0, h10_0] at this
    exact Bool.noConfusion this
  have hsite01 : ∀ j : Fin (latticeLen 0 1),
      j ≠ ⟨0, by rw [hLen]; omega⟩ → j ≠ ⟨1, by rw [hLen]; omega⟩ → η₀ j = η₁ j := by
    intro j hj0 hj1
    have hj0v : j.val ≠ 0 := fun h ↦ hj0 (Fin.ext h)
    have hj1v : j.val ≠ 1 := fun h ↦ hj1 (Fin.ext h)
    have hjlt : j.val < 2 := hLen ▸ j.isLt
    omega
  have hLhs :
      asepHamiltonianC (two_le_latticeLen_of_lt (by omega : (0 : ℤ) < 1)) 4 1
          (alphaHyp (asepW 4 1) (asepTheta 4 1) 1 0)
          (betaHyp (asepW 4 1) (asepTheta 4 1) 1 1)
          (gammaHyp (asepW 4 1) (asepTheta 4 1) 1 0)
          (deltaHyp (asepW 4 1) (asepTheta 4 1) 1 1) η₀ η₁ = -(4 : ℂ) := by
    rw [asepHamiltonianC_eq_pauli]
    have hk0 : ∀ k : Fin (latticeLen 0 1),
        (if hk : k.val + 1 < latticeLen 0 1 then
            ((4 : ℝ) : ℂ) • (localOp k pauliPlus * localOp ⟨k.val + 1, hk⟩ pauliMinus -
                localOp k (numOp (R := ℂ)) * localOp ⟨k.val + 1, hk⟩ (vacOp (R := ℂ))) +
              ((1 : ℝ) : ℂ) • (localOp k pauliMinus * localOp ⟨k.val + 1, hk⟩ pauliPlus -
                localOp k (vacOp (R := ℂ)) * localOp ⟨k.val + 1, hk⟩ (numOp (R := ℂ)))
          else 0) η₀ η₁ = if k.val = 0 then (4 : ℂ) else 0 := by
      intro k
      by_cases hk : k.val + 1 < latticeLen 0 1
      · have hk0' : k.val = 0 := by omega
        have hkself : k = ⟨0, by rw [hLen]; omega⟩ := by ext; exact hk0'
        have hk1 : (⟨k.val + 1, hk⟩ : Fin (latticeLen 0 1)) = ⟨1, by rw [hLen]; omega⟩ := by
          ext; dsimp; omega
        have hsitek : ∀ j : Fin (latticeLen 0 1),
            j ≠ k → j ≠ ⟨k.val + 1, hk⟩ → η₀ j = η₁ j := fun j hj0 hj1 ↦
          hsite01 j (hkself ▸ hj0) (hk1 ▸ hj1)
        have hηk0 : η₀ k = false := hkself ▸ h01_0
        have hηk1 : η₀ ⟨k.val + 1, hk⟩ = true := hk1 ▸ h01_1
        have hη1k0 : η₁ k = true := hkself ▸ h10_0
        have hη1k1 : η₁ ⟨k.val + 1, hk⟩ = false := hk1 ▸ h10_1
        rw [dite_eq_left hk, ite_eq_left hk0',
          localOp_mul_localOp_succ, localOp_mul_localOp_succ,
          localOp_mul_localOp_succ, localOp_mul_localOp_succ]
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
          bondOp_apply, Matrix.of_apply, hηk0, hηk1, hη1k0, hη1k1]
        simp only [ite_eq_left hsitek]
        norm_num
      · have hk0' : k.val ≠ 0 := by omega
        simp [hk, hk0']
    simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.sum_apply]
    rw [Finset.sum_congr rfl fun k _ ↦ hk0 k]
    have hsum4 : (∑ k : Fin (latticeLen 0 1), if k.val = 0 then (4 : ℂ) else 0) = 4 := by
      rw [Finset.sum_eq_single ⟨0, by rw [hLen]; omega⟩]
      · simp
      · intro b _ hb
        have hb0 : b.val ≠ 0 := fun h ↦ hb (Fin.ext h)
        simp [hb0]
      · simp
    rw [hsum4]
    simp [Matrix.sub_apply, Matrix.smul_apply, hloc0, hlocL]
  have hRhs :
      xxzHamiltonian (two_le_latticeLen_of_lt (by omega : (0 : ℤ) < 1)) (asepW 4 1) (asepTheta 4 1)
          (xxzE0 (latticeLen 0 1) 4 1
            (alphaHyp (asepW 4 1) (asepTheta 4 1) 1 0)
            (betaHyp (asepW 4 1) (asepTheta 4 1) 1 1)
            (gammaHyp (asepW 4 1) (asepTheta 4 1) 1 0)
            (deltaHyp (asepW 4 1) (asepTheta 4 1) 1 1))
          1 0 1 1 (thetaM (asepTheta 4 1) 1 0 0)
            (thetaP (asepTheta 4 1) 1 1 1) η₀ η₁ = -(2 : ℂ) := by
    rw [xxzHamiltonian_def, hw]
    have hk0 : ∀ k : Fin (latticeLen 0 1),
        (if hk : k.val + 1 < latticeLen 0 1 then
            localOp k pauliX * localOp ⟨k.val + 1, hk⟩ pauliX +
              localOp k pauliY * localOp ⟨k.val + 1, hk⟩ pauliY +
              (Real.cosh (asepTheta 4 1) : ℂ) •
                (localOp k pauliZ * localOp ⟨k.val + 1, hk⟩ pauliZ)
          else 0) η₀ η₁ = if k.val = 0 then (2 : ℂ) else 0 := by
      intro k
      by_cases hk : k.val + 1 < latticeLen 0 1
      · have hk0' : k.val = 0 := by omega
        have hkself : k = ⟨0, by rw [hLen]; omega⟩ := by ext; exact hk0'
        have hk1 : (⟨k.val + 1, hk⟩ : Fin (latticeLen 0 1)) = ⟨1, by rw [hLen]; omega⟩ := by
          ext; dsimp; omega
        have hsitek : ∀ j : Fin (latticeLen 0 1),
            j ≠ k → j ≠ ⟨k.val + 1, hk⟩ → η₀ j = η₁ j := fun j hj0 hj1 ↦
          hsite01 j (hkself ▸ hj0) (hk1 ▸ hj1)
        have hηk0 : η₀ k = false := hkself ▸ h01_0
        have hηk1 : η₀ ⟨k.val + 1, hk⟩ = true := hk1 ▸ h01_1
        have hη1k0 : η₁ k = true := hkself ▸ h10_0
        have hη1k1 : η₁ ⟨k.val + 1, hk⟩ = false := hk1 ▸ h10_1
        rw [dite_eq_left hk, ite_eq_left hk0',
          localOp_mul_localOp_succ, localOp_mul_localOp_succ, localOp_mul_localOp_succ]
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
          bondOp_apply, Matrix.of_apply, hηk0, hηk1, hη1k0, hη1k1]
        simp only [ite_eq_left hsitek]
        norm_num [Complex.I_sq]
      · have hk0' : k.val ≠ 0 := by omega
        simp [hk, hk0']
    simp only [Matrix.neg_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
      Matrix.sum_apply]
    rw [Finset.sum_congr rfl fun k _ ↦ hk0 k]
    have hsum2 : (∑ k : Fin (latticeLen 0 1), if k.val = 0 then (2 : ℂ) else 0) = 2 := by
      rw [Finset.sum_eq_single ⟨0, by rw [hLen]; omega⟩]
      · simp
      · intro b _ hb
        have hb0 : b.val ≠ 0 := fun h ↦ hb (Fin.ext h)
        simp [hb0]
      · simp
    rw [hsum2]
    simp [hloc0, hlocL, hne]
  rw [hLhs, hRhs] at hent
  norm_num at hent

end AppendixAErratum

end Papers.arxiv_2211_02844
