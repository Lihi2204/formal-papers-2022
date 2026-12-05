module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanni de Felice, Bob Coecke, "Quantum
   Linear Optics via String Diagrams", arXiv:2204.12985, https://arxiv.org/abs/2204.12985, DOI:
   https://doi.org/10.4204/EPTCS.394.6. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Papers.arxiv_2204_12985.FreeFock

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.LinearAlgebra.Matrix.PermanentInequality
import TauCeti.LinearAlgebra.Matrix.Permanent

/-!
# Bosonic Fock Space, Permanents, and Hong–Ou–Mandel (Section 3 of arXiv:2204.12985)

This module completes Section 3 of arXiv:2204.12985 on top of `FreeFock`:
* The bosonic Fock space $\mathcal{B}_n(\mathbb{C}^m) = \mathbb{C}(\Phi_{m, n})$ and
  $\mathcal{B}(\mathbb{C}^m) = \mathbb{C}(\mathbb{N}^m)$, the symmetrization maps
  $\alpha : \mathcal{F}_n(\mathbb{C}^m) \to \mathcal{B}_n(\mathbb{C}^m)$ (`alphaMap`) and its
  isometric Hilbert adjoint $\alpha^\dagger$ (`alphaDagger`), proving
  $\alpha \circ \alpha^\dagger = \mathrm{id}$ (`alphaMap_comp_alphaDagger`) together with a
  formal disproof of $\alpha^\dagger \circ \alpha = \mathrm{id}$
  (`not_alphaDagger_comp_alphaMap_eq_id`, correcting `main.tex:422`).
* **Theorem 3.1** (`bosonicFock_amplitude_eq_permanent`, `functorialModel_eq_permanentModel`):
  the bosonic amplitude $\langle J | \mathcal{B}_n(A) | I \rangle$ equals
  $\mathrm{Perm}(A_{I, J}) / \sqrt{N_I N_J}$, establishing exact equivalence between the
  functorial model (**Definition 3.1**, `functorialProb`) and the Aaronson–Arkhipov permanent
  model (**Definition 3.2**, `permanentProb`), together with Born-rule probability conservation
  (`sum_functorialProb_eq_one`).
* **Proposition 3.2** (`bosonicFockFunctor` and `instMonoidalBosonicFockFunctor`): the bosonic
  Fock space forms a strong monoidal functor
  $\mathcal{B} : \mathbf{Mat}_\oplus \to \mathbf{Vect}_\otimes$ satisfying
  $\mathcal{B}(A \oplus B) \cong \mathcal{B}(A) \otimes \mathcal{B}(B)$.
* **Example 3.1** (Hong–Ou–Mandel effect): exact permanent, amplitude, and probability
  computations for the 2-mode beam splitter on input $(1, 1)$.

## Main definitions

* `Papers.arxiv_2204_12985.BosonicFockSector`, `BosonicFock`, `alphaDagger`, `alphaMap`:
  bosonic Fock spaces and symmetrization maps.
* `Papers.arxiv_2204_12985.bosonicSectorMap`, `bosonicAmplitude`, `submatrixOcc`,
  `bosonicFockMap`, `bosonicFockFunctor`, `bosonicTensorEquiv`: bosonic Fock functor and its
  strong monoidal structure.
* `Papers.arxiv_2204_12985.functorialProb`, `permanentProb`: Definitions 3.1 and 3.2.

## Main results

* `Papers.arxiv_2204_12985.alphaMap_comp_alphaDagger` and
  `not_alphaDagger_comp_alphaMap_eq_id`: $\alpha \circ \alpha^\dagger = \mathrm{id}$ while
  $\alpha^\dagger \circ \alpha \neq \mathrm{id}$ (`main.tex:422`).
* `Papers.arxiv_2204_12985.bosonicFock_amplitude_eq_permanent` and
  `functorialModel_eq_permanentModel`: Theorem 3.1.
* `Papers.arxiv_2204_12985.instMonoidalBosonicFockFunctor`: Proposition 3.2.
* `Papers.arxiv_2204_12985.sum_functorialProb_eq_one`: Born-rule probability conservation.
* `Papers.arxiv_2204_12985.hom_unscaled_permanents`, `hom_bs_amplitudes`, `hom_bs_probs`:
  Example 3.1 (Hong–Ou–Mandel effect).
-/

public section

open CategoryTheory MonoidalCategory
open scoped Matrix TensorProduct

namespace Papers.arxiv_2204_12985

private lemma bosonic_finsupp_sum_apply {α ι M : Type*} [AddCommMonoid M]
    (s : Finset ι) (f : ι → (α →₀ M)) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  simp

/-! ### Bosonic Fock Space $\mathcal{B}$, $\alpha$, $\alpha^\dagger$, and Theorem 3.1 -/

/-- The $n$-particle sector $\mathcal{B}_n(\mathbb{C}^m) = \mathbb{C}(\Phi_{m, n})$ of the
bosonic Fock space on $m$ modes (`main.tex:402`). -/
abbrev BosonicFockSector (m n : ℕ) : Type := Occupation m n →₀ ℂ

/-- The full bosonic Fock space $\mathcal{B}(\mathbb{C}^m) = \bigoplus_{n=0}^\infty
\mathcal{B}_n(\mathbb{C}^m) \cong \mathbb{C}(\mathbb{N}^m)$ (`main.tex:392-402`). -/
abbrev BosonicFock (m : ℕ) : Type := (Fin m → ℕ) →₀ ℂ

/-- The isometric embedding $\alpha^\dagger : \mathcal{B}_n(\mathbb{C}^m) \to
\mathcal{F}_n(\mathbb{C}^m)$ (`main.tex:411`):
$\alpha^\dagger |I\rangle = \sqrt{N_I / n!} \sum_{X \in a^{-1}(I)} |X\rangle$. -/
noncomputable def alphaDagger (m n : ℕ) :
    BosonicFockSector m n →ₗ[ℂ] FreeFockSector m n :=
  Finsupp.lsum ℂ fun I ↦
    LinearMap.toSpanSingleton ℂ _
      ((Real.sqrt ((occFactorial I.1 : ℝ) / (n.factorial : ℝ)) : ℂ) •
        ∑ X : { X : Fin n → Fin m // occOf X = I }, Finsupp.single X.1 1)

/-- The symmetrization projection $\alpha : \mathcal{F}_n(\mathbb{C}^m) \to
\mathcal{B}_n(\mathbb{C}^m)$, the Hilbert adjoint of $\alpha^\dagger$ (`main.tex:406`, repaired
from the printed inverted normalization):
$\alpha |X\rangle = \sqrt{N_{a(X)} / n!} \, |a(X)\rangle$. -/
noncomputable def alphaMap (m n : ℕ) :
    FreeFockSector m n →ₗ[ℂ] BosonicFockSector m n :=
  Finsupp.lsum ℂ fun X ↦
    LinearMap.toSpanSingleton ℂ _
      ((Real.sqrt ((occFactorial (occOf X).1 : ℝ) / (n.factorial : ℝ)) : ℂ) •
        Finsupp.single (occOf X) 1)

theorem alphaDagger_single (m n : ℕ) (I : Occupation m n) :
    alphaDagger m n (Finsupp.single I 1) =
      (Real.sqrt ((occFactorial I.1 : ℝ) / (n.factorial : ℝ)) : ℂ) •
        ∑ X : { X : Fin n → Fin m // occOf X = I }, Finsupp.single X.1 1 := by
  simp [alphaDagger]

theorem alphaMap_single (m n : ℕ) (X : Fin n → Fin m) :
    alphaMap m n (Finsupp.single X 1) =
      (Real.sqrt ((occFactorial (occOf X).1 : ℝ) / (n.factorial : ℝ)) : ℂ) •
        Finsupp.single (occOf X) 1 := by
  simp [alphaMap]

/-- `alphaMap` is the exact Hilbert adjoint of `alphaDagger` on standard orthonormal bases:
$\langle I | \alpha | X \rangle = \overline{\langle X | \alpha^\dagger | I \rangle}$. -/
theorem alphaMap_adjoint_alphaDagger (m n : ℕ) (X : Fin n → Fin m) (I : Occupation m n) :
    alphaMap m n (Finsupp.single X 1) I =
      (starRingEnd ℂ) (alphaDagger m n (Finsupp.single I 1) X) := by
  rw [alphaMap_single, alphaDagger_single, Finsupp.smul_apply, Finsupp.smul_apply,
    smul_eq_mul, smul_eq_mul, bosonic_finsupp_sum_apply, map_mul, Complex.conj_ofReal]
  by_cases hXI : occOf X = I
  · subst hXI
    rw [Finsupp.single_eq_same, mul_one]
    rw [Finset.sum_eq_single ⟨X, rfl⟩]
    · simp [Finsupp.single_eq_same]
    · intro Y _ hY
      have hne : Y.1 ≠ X := fun h ↦ hY (Subtype.ext h)
      simp [hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · simp only [Finsupp.single_apply, hXI, ↓reduceIte, mul_zero]
    symm
    have hsum : ∑ Y : { Y : Fin n → Fin m // occOf Y = I },
        (if Y.1 = X then (1 : ℂ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun Y _ ↦ ?_
      have hne : Y.1 ≠ X := fun h ↦ hXI (h ▸ Y.2)
      simp [hne]
    rw [hsum, map_zero, mul_zero]

/-- **Isometry identity (`main.tex:422`, corrected direction)**:
$\alpha \circ \alpha^\dagger = \mathrm{id}_{\mathcal{B}_n(\mathbb{C}^m)}$. -/
theorem alphaMap_comp_alphaDagger (m n : ℕ) :
    alphaMap m n ∘ₗ alphaDagger m n = LinearMap.id := by
  ext I J
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, alphaDagger_single, map_smul, map_sum,
    alphaMap_single, Finsupp.smul_apply, bosonic_finsupp_sum_apply, smul_eq_mul,
    LinearMap.id_apply]
  have hterms : ∀ X : { X : Fin n → Fin m // occOf X = I },
      (Real.sqrt ((occFactorial (occOf X.1).1 : ℝ) / (n.factorial : ℝ)) : ℂ) *
        Finsupp.single (occOf X.1) (1 : ℂ) J =
      (Real.sqrt ((occFactorial I.1 : ℝ) / (n.factorial : ℝ)) : ℂ) *
        Finsupp.single I (1 : ℂ) J := by
    intro X; rw [X.2]
  rw [Finset.sum_congr rfl (fun X _ ↦ hterms X), Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hsq : (Real.sqrt ((occFactorial I.1 : ℝ) / (n.factorial : ℝ)) : ℂ) *
      (Real.sqrt ((occFactorial I.1 : ℝ) / (n.factorial : ℝ)) : ℂ) =
      ((occFactorial I.1 : ℝ) / (n.factorial : ℝ) : ℂ) := by
    norm_cast
    exact Real.mul_self_sqrt (by positivity)
  have hcard : ((Fintype.card { X : Fin n → Fin m // occOf X = I } : ℕ) : ℂ) *
      ((occFactorial I.1 : ℕ) : ℂ) = (n.factorial : ℂ) := by
    exact_mod_cast card_occFiber_mul_occFactorial I
  have hfac_ne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  calc
    (Real.sqrt ((occFactorial I.1 : ℝ) / (n.factorial : ℝ)) : ℂ) *
        ((Fintype.card { X : Fin n → Fin m // occOf X = I } : ℂ) *
          ((Real.sqrt ((occFactorial I.1 : ℝ) / (n.factorial : ℝ)) : ℂ) *
            Finsupp.single I (1 : ℂ) J))
        = ((Real.sqrt ((occFactorial I.1 : ℝ) / (n.factorial : ℝ)) : ℂ) *
            (Real.sqrt ((occFactorial I.1 : ℝ) / (n.factorial : ℝ)) : ℂ)) *
          (Fintype.card { X : Fin n → Fin m // occOf X = I } : ℂ) *
          Finsupp.single I (1 : ℂ) J := by ring
    _ = ((occFactorial I.1 : ℂ) / (n.factorial : ℂ)) *
          (Fintype.card { X : Fin n → Fin m // occOf X = I } : ℂ) *
          Finsupp.single I (1 : ℂ) J := by rw [hsq]; push_cast; rfl
    _ = (((Fintype.card { X : Fin n → Fin m // occOf X = I } : ℂ) *
          (occFactorial I.1 : ℂ)) / (n.factorial : ℂ)) * Finsupp.single I (1 : ℂ) J := by ring
    _ = ((n.factorial : ℂ) / (n.factorial : ℂ)) * Finsupp.single I (1 : ℂ) J := by rw [hcard]
    _ = Finsupp.single I (1 : ℂ) J := by rw [div_self hfac_ne, one_mul]

/-- **Disproof witness (`main.tex:422`)**: $\alpha^\dagger \circ \alpha \neq \mathrm{id}$ on
$\mathcal{F}_2(\mathbb{C}^2)$ (it is the symmetric-subspace projector, sending $|0, 1\rangle$ to
$\frac{1}{2}(|0, 1\rangle + |1, 0\rangle)$). -/
theorem not_alphaDagger_comp_alphaMap_eq_id :
    alphaDagger 2 2 ∘ₗ alphaMap 2 2 ≠ LinearMap.id := by
  intro h
  let X : Fin 2 → Fin 2 := ![0, 1]
  have hX := congrArg (fun f : FreeFockSector 2 2 →ₗ[ℂ] FreeFockSector 2 2 ↦
    f (Finsupp.single X 1) X) h
  simp only [LinearMap.comp_apply, alphaMap_single, map_smul, alphaDagger_single,
    Finsupp.smul_apply, smul_eq_mul, bosonic_finsupp_sum_apply, LinearMap.id_apply,
    Finsupp.single_eq_same] at hX
  have hocc : occFactorial (occOf X).1 = 1 := by
    rw [occFactorial_eq, Fin.prod_univ_two]
    have h0 : (occOf X).1 0 = 1 := by decide
    have h1 : (occOf X).1 1 = 1 := by decide
    rw [h0, h1]; decide
  have hsum : ∑ Y : { Y : Fin 2 → Fin 2 // occOf Y = occOf X },
      Finsupp.single Y.1 (1 : ℂ) X = 1 := by
    rw [Finset.sum_eq_single ⟨X, rfl⟩]
    · simp
    · intro Y _ hY
      have hne : Y.1 ≠ X := fun heq ↦ hY (Subtype.ext heq)
      simp [hne]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  rw [hocc, hsum] at hX
  have hsq : (Real.sqrt ((1 : ℝ) / ((2 : ℕ).factorial : ℝ)) : ℂ) *
      (Real.sqrt ((1 : ℝ) / ((2 : ℕ).factorial : ℝ)) : ℂ) = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
    norm_num
  have hhalf : (1 / 2 : ℂ) = 1 := by
    calc
      (1 / 2 : ℂ) = (Real.sqrt ((1 : ℝ) / ((2 : ℕ).factorial : ℝ)) : ℂ) *
          (Real.sqrt ((1 : ℝ) / ((2 : ℕ).factorial : ℝ)) : ℂ) := hsq.symm
      _ = 1 := by simpa [mul_one] using hX
  norm_num at hhalf

/-- The $n$-particle bosonic Fock action $\mathcal{B}_n(A) = \alpha A^{\otimes n} \alpha^\dagger$
(`main.tex:418`). -/
noncomputable def bosonicSectorMap {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℂ) (n : ℕ) :
    BosonicFockSector m n →ₗ[ℂ] BosonicFockSector k n :=
  alphaMap k n ∘ₗ freeFockSectorMap A n ∘ₗ alphaDagger m n

/-- Transition amplitude $\langle J | \mathcal{B}_n(A) | I \rangle$ between occupation states
$I \in \Phi_{m, n}$ and $J \in \Phi_{k, n}$. -/
noncomputable def bosonicAmplitude {m k n : ℕ} (A : Matrix (Fin m) (Fin k) ℂ)
    (I : Occupation m n) (J : Occupation k n) : ℂ :=
  bosonicSectorMap A n (Finsupp.single I 1) J

/-- The $n \times n$ repeated-row/column submatrix $A_{I, J}$ of $A$ associated to occupation
vectors $I \in \Phi_{m, n}$ and $J \in \Phi_{k, n}$ (`main.tex:444-448, 470`). -/
@[expose] def submatrixOcc {m k n : ℕ} (A : Matrix (Fin m) (Fin k) ℂ)
    (I : Occupation m n) (J : Occupation k n) : Matrix (Fin n) (Fin n) ℂ :=
  A.submatrix (canonicalWord I) (canonicalWord J)

/-- Choice of representatives $\hat X \in a^{-1}(I)$ and $\hat Y \in a^{-1}(J)$ does not change
$\mathrm{Perm}(A_{\hat X, \hat Y})$ (`main.tex:468-471`). -/
theorem permanent_submatrix_eq_submatrixOcc {m k n : ℕ} (A : Matrix (Fin m) (Fin k) ℂ)
    (I : Occupation m n) (J : Occupation k n)
    (X : Fin n → Fin m) (hX : occOf X = I) (Y : Fin n → Fin k) (hY : occOf Y = J) :
    (A.submatrix X Y).permanent = (submatrixOcc A I J).permanent := by
  rcases (occOf_eq_iff_exists_perm (canonicalWord I) X).mp
    ((occOf_canonicalWord I).trans hX.symm) with ⟨σ, rfl⟩
  rcases (occOf_eq_iff_exists_perm (canonicalWord J) Y).mp
    ((occOf_canonicalWord J).trans hY.symm) with ⟨τ, rfl⟩
  exact Matrix.permanent_submatrix_equiv (submatrixOcc A I J) σ τ

/-- **Theorem 3.1 (amplitude–permanent formula, `main.tex:453-472`)**: For every $m \times k$
complex matrix $A$ (in particular every unitary $U$) and occupation states
$I \in \Phi_{m, n}$, $J \in \Phi_{k, n}$,
$$\langle J | \mathcal{B}_n(A) | I \rangle = \frac{\mathrm{Perm}(A_{I, J})}{\sqrt{N_I N_J}}.$$ -/
theorem bosonicFock_amplitude_eq_permanent {m k n : ℕ} (A : Matrix (Fin m) (Fin k) ℂ)
    (I : Occupation m n) (J : Occupation k n) :
    bosonicAmplitude A I J =
      (submatrixOcc A I J).permanent /
        (Real.sqrt ((occFactorial I.1 : ℝ) * (occFactorial J.1 : ℝ)) : ℂ) := by
  unfold bosonicAmplitude bosonicSectorMap
  simp only [LinearMap.comp_apply, alphaDagger_single, map_smul, map_sum,
    freeFockSectorMap_single, alphaMap_single, Finsupp.smul_apply, bosonic_finsupp_sum_apply,
    smul_eq_mul]
  have hinner : ∀ X : { X : Fin n → Fin m // occOf X = I },
      ∑ Y : Fin n → Fin k,
        (∏ i : Fin n, A (X.1 i) (Y i)) *
          ((Real.sqrt ((occFactorial (occOf Y).1 : ℝ) / (n.factorial : ℝ)) : ℂ) *
            Finsupp.single (occOf Y) (1 : ℂ) J) =
      (Real.sqrt ((occFactorial J.1 : ℝ) / (n.factorial : ℝ)) : ℂ) *
        ∑ Y : { Y : Fin n → Fin k // occOf Y = J }, ∏ i : Fin n, A (X.1 i) (Y.1 i) := by
    intro X
    rw [Finset.mul_sum]
    have hfilt : ∑ Y : Fin n → Fin k,
        (∏ i : Fin n, A (X.1 i) (Y i)) *
          ((Real.sqrt ((occFactorial (occOf Y).1 : ℝ) / (n.factorial : ℝ)) : ℂ) *
            Finsupp.single (occOf Y) (1 : ℂ) J) =
        ∑ Y ∈ Finset.univ.filter (fun Y : Fin n → Fin k ↦ occOf Y = J),
          (Real.sqrt ((occFactorial J.1 : ℝ) / (n.factorial : ℝ)) : ℂ) *
            ∏ i : Fin n, A (X.1 i) (Y i) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun Y _ ↦ ?_
      by_cases hYJ : occOf Y = J
      · simp [hYJ, mul_comm]
      · simp [hYJ]
    rw [hfilt]
    exact Finset.sum_subtype (Finset.univ.filter fun Y : Fin n → Fin k ↦ occOf Y = J)
      (p := fun Y : Fin n → Fin k ↦ occOf Y = J) (fun _ ↦ by simp)
      (fun Y ↦ (Real.sqrt ((occFactorial J.1 : ℝ) / (n.factorial : ℝ)) : ℂ) *
        ∏ i : Fin n, A (X.1 i) (Y i))
  simp_rw [hinner]
  have hconstX : ∀ X : { X : Fin n → Fin m // occOf X = I },
      ∑ Y : { Y : Fin n → Fin k // occOf Y = J }, ∏ i : Fin n, A (X.1 i) (Y.1 i) =
      ∑ Y : { Y : Fin n → Fin k // occOf Y = J },
        ∏ i : Fin n, A (canonicalWord I i) (Y.1 i) := by
    intro X
    rcases (occOf_eq_iff_exists_perm (canonicalWord I) X.1).mp
      ((occOf_canonicalWord I).trans X.2.symm) with ⟨τ, hτ⟩
    rw [hτ]
    let eY : { Y : Fin n → Fin k // occOf Y = J } ≃ { Y : Fin n → Fin k // occOf Y = J } :=
      { toFun := fun ⟨Y, hY⟩ ↦ ⟨Y ∘ ⇑(τ⁻¹), by rw [occOf_comp_perm, hY]⟩
        invFun := fun ⟨Y, hY⟩ ↦ ⟨Y ∘ ⇑τ, by rw [occOf_comp_perm, hY]⟩
        left_inv := fun ⟨Y, _⟩ ↦ Subtype.ext (by funext i; simp)
        right_inv := fun ⟨Y, _⟩ ↦ Subtype.ext (by funext i; simp) }
    rw [← Equiv.sum_comp eY.symm]
    refine Finset.sum_congr rfl fun Y _ ↦ ?_
    exact Equiv.prod_comp τ (fun i ↦ A (canonicalWord I i) (Y.1 i))
  have hsumX : ∑ X : { X : Fin n → Fin m // occOf X = I },
      (Real.sqrt ((occFactorial J.1 : ℝ) / (n.factorial : ℝ)) : ℂ) *
        ∑ Y : { Y : Fin n → Fin k // occOf Y = J }, ∏ i : Fin n, A (X.1 i) (Y.1 i) =
      (Fintype.card { X : Fin n → Fin m // occOf X = I } : ℂ) *
        ((Real.sqrt ((occFactorial J.1 : ℝ) / (n.factorial : ℝ)) : ℂ) *
          ∑ Y : { Y : Fin n → Fin k // occOf Y = J },
            ∏ i : Fin n, A (canonicalWord I i) (Y.1 i)) := by
    rw [Finset.sum_congr rfl (fun X _ ↦ by rw [hconstX X]), Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
  rw [hsumX]
  have hperm : (occFactorial J.1 : ℂ) *
      ∑ Y : { Y : Fin n → Fin k // occOf Y = J }, ∏ i : Fin n, A (canonicalWord I i) (Y.1 i) =
      (submatrixOcc A I J).permanent := by
    rw [← sum_perm_comp_eq_occFactorial_mul_sum_fiber (R := ℂ) J (canonicalWord J)
      (occOf_canonicalWord J) (fun Y ↦ ∏ i : Fin n, A (canonicalWord I i) (Y i))]
    rw [← Matrix.permanent_transpose]
    rfl
  have hcardI : (Fintype.card { X : Fin n → Fin m // occOf X = I } : ℂ) *
      (occFactorial I.1 : ℂ) = (n.factorial : ℂ) := by
    exact_mod_cast card_occFiber_mul_occFactorial I
  have hNI_pos : (0 : ℝ) < (occFactorial I.1 : ℝ) := Nat.cast_pos.mpr (occFactorial_pos I.1)
  have hNJ_pos : (0 : ℝ) < (occFactorial J.1 : ℝ) := Nat.cast_pos.mpr (occFactorial_pos J.1)
  have hnf_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hNI_ne : (occFactorial I.1 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (occFactorial_ne_zero I.1)
  have hNJ_ne : (occFactorial J.1 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (occFactorial_ne_zero J.1)
  have hnf_ne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hsqrt_prod :
      (Real.sqrt ((occFactorial I.1 : ℝ) / (n.factorial : ℝ)) : ℂ) *
        (Real.sqrt ((occFactorial J.1 : ℝ) / (n.factorial : ℝ)) : ℂ) =
      (Real.sqrt ((occFactorial I.1 : ℝ) * (occFactorial J.1 : ℝ)) : ℂ) / (n.factorial : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.sqrt_mul (by positivity), div_mul_div_comm,
      Real.sqrt_div (by positivity), Real.sqrt_mul_self hnf_pos.le, Complex.ofReal_div]
    rfl
  have hsqrt_sq :
      (Real.sqrt ((occFactorial I.1 : ℝ) * (occFactorial J.1 : ℝ)) : ℂ) *
        (Real.sqrt ((occFactorial I.1 : ℝ) * (occFactorial J.1 : ℝ)) : ℂ) =
      (occFactorial I.1 : ℂ) * (occFactorial J.1 : ℂ) := by
    norm_cast
    exact Real.mul_self_sqrt (by positivity)
  have hsqrt_ne : (Real.sqrt ((occFactorial I.1 : ℝ) * (occFactorial J.1 : ℝ)) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (mul_pos hNI_pos hNJ_pos)).ne'
  have hcard_div : (Fintype.card { X : Fin n → Fin m // occOf X = I } : ℂ) =
      (n.factorial : ℂ) / (occFactorial I.1 : ℂ) := eq_div_of_mul_eq hNI_ne hcardI
  have hsumJ_div : ∑ Y : { Y : Fin n → Fin k // occOf Y = J },
      ∏ i : Fin n, A (canonicalWord I i) (Y.1 i) =
      (submatrixOcc A I J).permanent / (occFactorial J.1 : ℂ) :=
    eq_div_of_mul_eq hNJ_ne (by rw [mul_comm]; exact hperm)
  calc
    (Real.sqrt ((occFactorial I.1 : ℝ) / (n.factorial : ℝ)) : ℂ) *
        ((Fintype.card { X : Fin n → Fin m // occOf X = I } : ℂ) *
          ((Real.sqrt ((occFactorial J.1 : ℝ) / (n.factorial : ℝ)) : ℂ) *
            ∑ Y : { Y : Fin n → Fin k // occOf Y = J },
              ∏ i : Fin n, A (canonicalWord I i) (Y.1 i)))
        = ((Real.sqrt ((occFactorial I.1 : ℝ) / (n.factorial : ℝ)) : ℂ) *
            (Real.sqrt ((occFactorial J.1 : ℝ) / (n.factorial : ℝ)) : ℂ)) *
          (Fintype.card { X : Fin n → Fin m // occOf X = I } : ℂ) *
          (∑ Y : { Y : Fin n → Fin k // occOf Y = J },
            ∏ i : Fin n, A (canonicalWord I i) (Y.1 i)) := by ring
    _ = ((Real.sqrt ((occFactorial I.1 : ℝ) * (occFactorial J.1 : ℝ)) : ℂ) / (n.factorial : ℂ)) *
          ((n.factorial : ℂ) / (occFactorial I.1 : ℂ)) *
          ((submatrixOcc A I J).permanent / (occFactorial J.1 : ℂ)) := by
            rw [hsqrt_prod, hcard_div, hsumJ_div]
    _ = (submatrixOcc A I J).permanent *
          (Real.sqrt ((occFactorial I.1 : ℝ) * (occFactorial J.1 : ℝ)) : ℂ) /
          ((occFactorial I.1 : ℂ) * (occFactorial J.1 : ℂ)) := by
            field_simp [hnf_ne, hNI_ne, hNJ_ne]
    _ = (submatrixOcc A I J).permanent *
          (Real.sqrt ((occFactorial I.1 : ℝ) * (occFactorial J.1 : ℝ)) : ℂ) /
          ((Real.sqrt ((occFactorial I.1 : ℝ) * (occFactorial J.1 : ℝ)) : ℂ) *
            (Real.sqrt ((occFactorial I.1 : ℝ) * (occFactorial J.1 : ℝ)) : ℂ)) := by
            rw [hsqrt_sq]
    _ = (submatrixOcc A I J).permanent /
          (Real.sqrt ((occFactorial I.1 : ℝ) * (occFactorial J.1 : ℝ)) : ℂ) := by
            field_simp [hsqrt_ne]

/-! ### Functoriality and Strong Monoidality of $\mathcal{B}$ (Proposition 3.2) -/

private lemma alphaDagger_comp_alphaMap_comm_freeFockSectorMap {m k : ℕ}
    (A : Matrix (Fin m) (Fin k) ℂ) (n : ℕ) :
    (alphaDagger k n ∘ₗ alphaMap k n) ∘ₗ freeFockSectorMap A n =
      freeFockSectorMap A n ∘ₗ (alphaDagger m n ∘ₗ alphaMap m n) := by
  have hPsym : ∀ (p : ℕ) (X Y : Fin n → Fin p),
      (alphaDagger p n ∘ₗ alphaMap p n) (Finsupp.single X 1) Y =
        if occOf Y = occOf X then
          ((occFactorial (occOf X).1 : ℂ) / (n.factorial : ℂ))
        else 0 := by
    intro p X Y
    simp only [LinearMap.comp_apply, alphaMap_single, map_smul, alphaDagger_single,
      Finsupp.smul_apply, smul_eq_mul, bosonic_finsupp_sum_apply]
    have hsq : (Real.sqrt ((occFactorial (occOf X).1 : ℝ) / (n.factorial : ℝ)) : ℂ) *
        (Real.sqrt ((occFactorial (occOf X).1 : ℝ) / (n.factorial : ℝ)) : ℂ) =
        ((occFactorial (occOf X).1 : ℂ) / (n.factorial : ℂ)) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
      push_cast; rfl
    by_cases hYX : occOf Y = occOf X
    · simp only [hYX, ↓reduceIte]
      rw [Finset.sum_eq_single ⟨Y, hYX⟩]
      · simp only [Finsupp.single_eq_same, mul_one, hsq]
      · intro Z _ hZ
        have hne : Z.1 ≠ Y := fun heq ↦ hZ (Subtype.ext heq)
        simp [hne]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · simp only [hYX, ↓reduceIte]
      have hsum : ∑ Z : { Z : Fin n → Fin p // occOf Z = occOf X },
          Finsupp.single Z.1 (1 : ℂ) Y = 0 := by
        refine Finset.sum_eq_zero fun Z _ ↦ ?_
        have hne : Z.1 ≠ Y := fun heq ↦ hYX (heq ▸ Z.2)
        simp [hne]
      rw [hsum, mul_zero, mul_zero]
  have hPsym_perm : ∀ (p : ℕ) (X : Fin n → Fin p),
      (alphaDagger p n) ((alphaMap p n) (Finsupp.single X 1)) =
        ((n.factorial : ℂ)⁻¹) • ∑ σ : Equiv.Perm (Fin n), Finsupp.single (X ∘ σ) 1 := by
    intro p X
    ext Y
    change (alphaDagger p n ∘ₗ alphaMap p n) (Finsupp.single X 1) Y = _
    rw [hPsym, Finsupp.smul_apply, smul_eq_mul, bosonic_finsupp_sum_apply]
    have hsum := sum_perm_comp_eq_occFactorial_mul_sum_fiber (R := ℂ) (occOf X) X rfl
      (fun Z ↦ Finsupp.single Z (1 : ℂ) Y)
    rw [hsum]
    by_cases hYX : occOf Y = occOf X
    · simp only [hYX, ↓reduceIte]
      rw [Finset.sum_eq_single ⟨Y, hYX⟩]
      · simp [div_eq_inv_mul]
      · intro Z _ hZ
        have hne : Z.1 ≠ Y := fun heq ↦ hZ (Subtype.ext heq)
        simp [hne]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · simp only [hYX, ↓reduceIte]
      have hz : ∑ Z : { Z : Fin n → Fin p // occOf Z = occOf X },
          Finsupp.single Z.1 (1 : ℂ) Y = 0 := by
        refine Finset.sum_eq_zero fun Z _ ↦ ?_
        have hne : Z.1 ≠ Y := fun heq ↦ hYX (heq ▸ Z.2)
        simp [hne]
      rw [hz, mul_zero, mul_zero]
  ext X Z
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
  rw [freeFockSectorMap_single, map_sum, map_sum, hPsym_perm m X, map_smul, map_sum]
  simp only [map_smul, hPsym_perm k, freeFockSectorMap_single, Finsupp.smul_apply,
    bosonic_finsupp_sum_apply, smul_eq_mul]
  have hLHS : ∑ Y : Fin n → Fin k,
      (∏ i : Fin n, A (X i) (Y i)) *
        ((n.factorial : ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin n), Finsupp.single (Y ∘ σ) (1 : ℂ) Z) =
      (n.factorial : ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin n), ∑ Y : Fin n → Fin k,
        (∏ i : Fin n, A (X i) (Y i)) * Finsupp.single (Y ∘ σ) (1 : ℂ) Z := by
    rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun Y _ ↦ Finset.sum_congr rfl fun σ _ ↦ by ring
  rw [hLHS]
  congr 1
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  let eY : (Fin n → Fin k) ≃ (Fin n → Fin k) :=
    { toFun := fun Y ↦ Y ∘ σ
      invFun := fun Y ↦ Y ∘ ⇑(σ⁻¹)
      left_inv := fun Y ↦ by funext i; simp
      right_inv := fun Y ↦ by funext i; simp }
  rw [← Equiv.sum_comp eY.symm]
  refine Finset.sum_congr rfl fun Y _ ↦ ?_
  have hY : (eY.symm Y) ∘ σ = Y := by funext i; simp [eY]
  rw [hY]
  congr 1
  calc
    ∏ i : Fin n, A (X i) (Y (σ⁻¹ i))
        = ∏ i : Fin n, A (X (σ i)) (Y (σ⁻¹ (σ i))) :=
          (Equiv.prod_comp σ (fun i ↦ A (X i) (Y (σ⁻¹ i)))).symm
    _ = ∏ i : Fin n, A (X (σ i)) (Y i) := by simp

theorem bosonicSectorMap_one (m n : ℕ) :
    bosonicSectorMap (1 : Matrix (Fin m) (Fin m) ℂ) n = LinearMap.id := by
  unfold bosonicSectorMap
  rw [freeFockSectorMap_one, LinearMap.id_comp, alphaMap_comp_alphaDagger]

theorem bosonicSectorMap_mul {m k l : ℕ} (A : Matrix (Fin m) (Fin k) ℂ)
    (B : Matrix (Fin k) (Fin l) ℂ) (n : ℕ) :
    bosonicSectorMap (A * B) n = bosonicSectorMap B n ∘ₗ bosonicSectorMap A n := by
  unfold bosonicSectorMap
  rw [freeFockSectorMap_mul]
  have hcomm := alphaDagger_comp_alphaMap_comm_freeFockSectorMap A n
  have hstep1 : (alphaDagger m n ∘ₗ alphaMap m n) ∘ₗ alphaDagger m n = alphaDagger m n := by
    rw [LinearMap.comp_assoc, alphaMap_comp_alphaDagger, LinearMap.comp_id]
  calc
    alphaMap l n ∘ₗ (freeFockSectorMap B n ∘ₗ freeFockSectorMap A n) ∘ₗ alphaDagger m n
        = alphaMap l n ∘ₗ freeFockSectorMap B n ∘ₗ freeFockSectorMap A n ∘ₗ
            ((alphaDagger m n ∘ₗ alphaMap m n) ∘ₗ alphaDagger m n) := by
          simp only [hstep1, LinearMap.comp_assoc]
    _ = alphaMap l n ∘ₗ freeFockSectorMap B n ∘ₗ
          (((alphaDagger k n ∘ₗ alphaMap k n) ∘ₗ freeFockSectorMap A n) ∘ₗ alphaDagger m n) := by
          simp only [← LinearMap.comp_assoc, hcomm]
    _ = (alphaMap l n ∘ₗ freeFockSectorMap B n ∘ₗ alphaDagger k n) ∘ₗ
          (alphaMap k n ∘ₗ freeFockSectorMap A n ∘ₗ alphaDagger m n) := by
          simp only [LinearMap.comp_assoc]

theorem bosonicSectorMap_reindexMatrix {m k : ℕ} (e : Fin m ≃ Fin k) (n : ℕ)
    (I : Occupation m n) :
    bosonicSectorMap (reindexMatrix e) n (Finsupp.single I 1) =
      Finsupp.single ⟨I.1 ∘ e.symm, (Equiv.sum_comp e.symm I.1).trans I.2⟩ 1 := by
  ext J
  change bosonicAmplitude (reindexMatrix e) I J = _
  rw [bosonicFock_amplitude_eq_permanent, Finsupp.single_apply]
  let I' : Occupation k n := ⟨I.1 ∘ e.symm, (Equiv.sum_comp e.symm I.1).trans I.2⟩
  have hocc_eX : occOf (e ∘ canonicalWord I) = I' := by
    apply Subtype.ext
    funext j
    simp only [occOf_val, I', Function.comp_apply]
    have hI := congrFun (congrArg Subtype.val (occOf_canonicalWord I)) (e.symm j)
    rw [← hI, occOf_val]
    refine Finset.card_bij (fun i _ ↦ i) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact (e.eq_symm_apply).mpr hi
    · intro _ _ _ _ h; exact h
    · intro i hi
      refine ⟨i, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact (e.eq_symm_apply).mp hi
  have hfacI' : occFactorial I'.1 = occFactorial I.1 := occFactorial_comp_equiv e I.1
  by_cases hJI' : I' = J
  · subst hJI'
    have hperm : (submatrixOcc (reindexMatrix e) I I').permanent = (occFactorial I'.1 : ℂ) := by
      rw [← permanent_submatrix_eq_submatrixOcc (reindexMatrix e) I I' (canonicalWord I)
        (occOf_canonicalWord I) (e ∘ canonicalWord I) hocc_eX]
      rw [← Matrix.permanent_transpose]
      change ∑ σ : Equiv.Perm (Fin n),
        ∏ i : Fin n, reindexMatrix e (canonicalWord I i) (e (canonicalWord I (σ i))) = _
      have hterm : ∀ σ : Equiv.Perm (Fin n),
          ∏ i : Fin n, reindexMatrix e (canonicalWord I i) (e (canonicalWord I (σ i))) =
            if canonicalWord I ∘ σ = canonicalWord I then (1 : ℂ) else 0 := by
        intro σ
        by_cases hσ : canonicalWord I ∘ σ = canonicalWord I
        · simp only [hσ, ↓reduceIte]
          refine Finset.prod_eq_one fun i _ ↦ ?_
          have hi : canonicalWord I (σ i) = canonicalWord I i := congrFun hσ i
          simp [reindexMatrix_apply, hi]
        · simp only [hσ, ↓reduceIte]
          have hex : ∃ i : Fin n, canonicalWord I (σ i) ≠ canonicalWord I i := by
            by_contra h
            push Not at h
            exact hσ (funext h)
          rcases hex with ⟨i, hi⟩
          refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
          have hne : e (canonicalWord I i) ≠ e (canonicalWord I (σ i)) :=
            fun heq ↦ hi (e.injective heq).symm
          simp [reindexMatrix_apply, hne]
      simp_rw [hterm]
      rw [Finset.sum_boole, ← Fintype.card_subtype, card_perm_stab, occOf_canonicalWord, hfacI']
    rw [hperm, hfacI']
    have hpos : (0 : ℝ) < (occFactorial I.1 : ℝ) := Nat.cast_pos.mpr (occFactorial_pos I.1)
    have hne : (occFactorial I.1 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (occFactorial_ne_zero I.1)
    have hsqrt : (Real.sqrt ((occFactorial I.1 : ℝ) * (occFactorial I.1 : ℝ)) : ℂ) =
        (occFactorial I.1 : ℂ) := by
      exact_mod_cast Real.sqrt_mul_self hpos.le
    rw [hsqrt, div_self hne]
    simp [I']
  · have hperm : (submatrixOcc (reindexMatrix e) I J).permanent = 0 := by
      rw [← Matrix.permanent_transpose]
      refine Finset.sum_eq_zero fun σ _ ↦ ?_
      have hne_word : canonicalWord J ∘ σ ≠ e ∘ canonicalWord I := by
        intro heq
        apply hJI'
        rw [← hocc_eX, ← heq, occOf_comp_perm, occOf_canonicalWord]
      have hex : ∃ i : Fin n, e (canonicalWord I i) ≠ canonicalWord J (σ i) := by
        by_contra h
        push Not at h
        exact hne_word (funext fun i ↦ (h i).symm)
      rcases hex with ⟨i, hi⟩
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp [submatrixOcc, reindexMatrix_apply, hi]
    rw [hperm, zero_div]
    symm
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hJI'

/-- Action of an $m \times k$ complex matrix $A$ on the full bosonic Fock space
$\mathcal{B}(\mathbb{C}^m) = \mathbb{C}(\mathbb{N}^m)$ (`main.tex:418`). -/
noncomputable def bosonicFockMap {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℂ) :
    BosonicFock m →ₗ[ℂ] BosonicFock k :=
  Finsupp.lsum ℂ fun s ↦
    LinearMap.toSpanSingleton ℂ _
      (∑ J : Occupation k (∑ i : Fin m, s i),
        bosonicAmplitude A ⟨s, rfl⟩ J • Finsupp.single J.1 1)

theorem bosonicFockMap_single {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℂ) (s : Fin m → ℕ) :
    bosonicFockMap A (Finsupp.single s 1) =
      ∑ J : Occupation k (∑ i : Fin m, s i),
        bosonicAmplitude A ⟨s, rfl⟩ J • Finsupp.single J.1 1 := by
  simp [bosonicFockMap]

theorem bosonicFockMap_single_apply {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℂ)
    (s : Fin m → ℕ) (t : Fin k → ℕ) :
    bosonicFockMap A (Finsupp.single s 1) t =
      if h : ∑ j : Fin k, t j = ∑ i : Fin m, s i then
        bosonicAmplitude A ⟨s, rfl⟩ ⟨t, h⟩
      else 0 := by
  rw [bosonicFockMap_single, bosonic_finsupp_sum_apply]
  split_ifs with hsum
  · rw [Finset.sum_eq_single ⟨t, hsum⟩]
    · simp
    · intro J _ hJ
      have hne : J.1 ≠ t := fun h ↦ hJ (Subtype.ext h)
      simp [hne]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · refine Finset.sum_eq_zero fun J _ ↦ ?_
    have hne : J.1 ≠ t := fun h ↦ hsum (h ▸ J.2)
    simp [hne]

theorem bosonicFockMap_one (m : ℕ) :
    bosonicFockMap (1 : Matrix (Fin m) (Fin m) ℂ) = LinearMap.id := by
  ext s t
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, bosonicFockMap_single_apply,
    LinearMap.id_apply, Finsupp.single_apply]
  by_cases hst : s = t
  · subst hst
    simp only [↓reduceDIte, ↓reduceIte]
    change bosonicSectorMap (1 : Matrix (Fin m) (Fin m) ℂ) (∑ i, s i)
      (Finsupp.single ⟨s, rfl⟩ 1) ⟨s, rfl⟩ = 1
    rw [bosonicSectorMap_one]
    simp
  · simp only [hst, ↓reduceIte]
    split_ifs with hsum
    · change bosonicSectorMap (1 : Matrix (Fin m) (Fin m) ℂ) (∑ i, s i)
        (Finsupp.single ⟨s, rfl⟩ 1) ⟨t, hsum⟩ = 0
      rw [bosonicSectorMap_one]
      have hne : (⟨s, rfl⟩ : Occupation m (∑ i, s i)) ≠ ⟨t, hsum⟩ :=
        fun h ↦ hst (congrArg Subtype.val h)
      simp [hne]
    · rfl

private lemma bosonicAmplitude_cast_n {k l n₁ n₂ : ℕ} (B : Matrix (Fin k) (Fin l) ℂ)
    (t : Fin k → ℕ) (u : Fin l → ℕ) (ht₁ : ∑ j, t j = n₁) (hu₁ : ∑ r, u r = n₁)
    (ht₂ : ∑ j, t j = n₂) (hu₂ : ∑ r, u r = n₂) :
    bosonicAmplitude B ⟨t, ht₁⟩ ⟨u, hu₁⟩ = bosonicAmplitude B ⟨t, ht₂⟩ ⟨u, hu₂⟩ := by
  have hn : n₁ = n₂ := ht₁.symm.trans ht₂
  subst hn
  rfl

theorem bosonicFockMap_mul {m k l : ℕ} (A : Matrix (Fin m) (Fin k) ℂ)
    (B : Matrix (Fin k) (Fin l) ℂ) :
    bosonicFockMap (A * B) = bosonicFockMap B ∘ₗ bosonicFockMap A := by
  ext s u
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
  rw [bosonicFockMap_single_apply, bosonicFockMap_single, map_sum, bosonic_finsupp_sum_apply]
  simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, bosonicFockMap_single_apply]
  split_ifs with hsum
  · have hmul := congrArg (fun f : BosonicFockSector m (∑ i, s i) →ₗ[ℂ]
      BosonicFockSector l (∑ i, s i) ↦ f (Finsupp.single ⟨s, rfl⟩ 1) ⟨u, hsum⟩)
      (bosonicSectorMap_mul A B (∑ i, s i))
    change bosonicSectorMap (A * B) (∑ i, s i) (Finsupp.single ⟨s, rfl⟩ 1) ⟨u, hsum⟩ = _
    rw [hmul]
    simp only [LinearMap.comp_apply]
    have hexpand : bosonicSectorMap A (∑ i, s i) (Finsupp.single ⟨s, rfl⟩ 1) =
        ∑ J : Occupation k (∑ i, s i), bosonicAmplitude A ⟨s, rfl⟩ J • Finsupp.single J 1 := by
      ext J
      rw [bosonic_finsupp_sum_apply, Finset.sum_eq_single J]
      · simp [bosonicAmplitude]
      · intro K _ hK; simp [hK]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    rw [hexpand, map_sum, bosonic_finsupp_sum_apply]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    have hJu : ∑ r : Fin l, u r = ∑ j : Fin k, J.1 j := hsum.trans J.2.symm
    simp only [hJu, ↓reduceDIte, map_smul, Finsupp.smul_apply, smul_eq_mul]
    congr 1
    exact bosonicAmplitude_cast_n B J.1 u J.2 hsum rfl hJu
  · symm
    refine Finset.sum_eq_zero fun J _ ↦ ?_
    have hne : ∑ r : Fin l, u r ≠ ∑ j : Fin k, J.1 j := by rw [J.2]; exact hsum
    simp [hne]

theorem bosonicFockMap_reindexMatrix {m k : ℕ} (e : Fin m ≃ Fin k) (s : Fin m → ℕ) :
    bosonicFockMap (reindexMatrix e) (Finsupp.single s 1) =
      Finsupp.single (s ∘ e.symm) 1 := by
  ext t
  rw [bosonicFockMap_single_apply, Finsupp.single_apply]
  have hsum_e : ∑ j : Fin k, (s ∘ e.symm) j = ∑ i : Fin m, s i := Equiv.sum_comp e.symm s
  by_cases hst : s ∘ e.symm = t
  · subst hst
    simp only [hsum_e, ↓reduceDIte, ↓reduceIte]
    change bosonicSectorMap (reindexMatrix e) (∑ i, s i)
      (Finsupp.single ⟨s, rfl⟩ 1) ⟨s ∘ e.symm, hsum_e⟩ = 1
    rw [bosonicSectorMap_reindexMatrix]
    simp
  · simp only [hst, ↓reduceIte]
    split_ifs with hsum
    · change bosonicSectorMap (reindexMatrix e) (∑ i, s i)
        (Finsupp.single ⟨s, rfl⟩ 1) ⟨t, hsum⟩ = 0
      rw [bosonicSectorMap_reindexMatrix]
      have hne : (⟨s ∘ e.symm, hsum_e⟩ : Occupation k (∑ i, s i)) ≠ ⟨t, hsum⟩ :=
        fun h ↦ hst (congrArg Subtype.val h)
      simp [hne]
    · rfl

/-- **Proposition 3.2 (functor, `main.tex:415-420`)**: The bosonic Fock space functor
$\mathcal{B} : \mathbf{Mat}_\oplus \to \mathbf{Vect}_\otimes$. -/
@[expose] noncomputable def bosonicFockFunctor : MatPlus ⥤ ModuleCat.{0} ℂ where
  obj m := ModuleCat.of ℂ (BosonicFock m.size)
  map f := ModuleCat.ofHom (bosonicFockMap f.toMatrix)
  map_id m := ModuleCat.hom_ext (by
    change bosonicFockMap (1 : Matrix (Fin m.size) (Fin m.size) ℂ) = LinearMap.id
    exact bosonicFockMap_one m.size)
  map_comp f g := ModuleCat.hom_ext (by
    change bosonicFockMap (f.toMatrix * g.toMatrix) =
      bosonicFockMap g.toMatrix ∘ₗ bosonicFockMap f.toMatrix
    exact bosonicFockMap_mul f.toMatrix g.toMatrix)

/-- Bijection $(s_1, s_2) \mapsto \mathrm{append}(s_1, s_2)$ between occupation vectors on
$m_1, m_2$ modes and on $m_1 + m_2$ modes. -/
def occAppendEquiv (m₁ m₂ : ℕ) : (Fin m₁ → ℕ) × (Fin m₂ → ℕ) ≃ (Fin (m₁ + m₂) → ℕ) where
  toFun p := Fin.append p.1 p.2
  invFun s := (fun i ↦ s (Fin.castAdd m₂ i), fun j ↦ s (Fin.natAdd m₁ j))
  left_inv p := by ext i <;> simp
  right_inv s := by
    funext i
    refine Fin.addCases ?_ ?_ i <;> simp

/-- Strong monoidal structure isomorphism
$\mathcal{B}(\mathbb{C}^{m_1}) \otimes \mathcal{B}(\mathbb{C}^{m_2}) \simeq
\mathcal{B}(\mathbb{C}^{m_1 + m_2})$ (`main.tex:419`). -/
noncomputable def bosonicTensorEquiv (m₁ m₂ : ℕ) :
    (BosonicFock m₁ ⊗[ℂ] BosonicFock m₂) ≃ₗ[ℂ] BosonicFock (m₁ + m₂) :=
  (finsuppTensorFinsupp' ℂ (Fin m₁ → ℕ) (Fin m₂ → ℕ)).trans
    (Finsupp.domLCongr (occAppendEquiv m₁ m₂))

theorem bosonicTensorEquiv_single_tmul_single (m₁ m₂ : ℕ) (s₁ : Fin m₁ → ℕ) (s₂ : Fin m₂ → ℕ) :
    bosonicTensorEquiv m₁ m₂ (Finsupp.single s₁ 1 ⊗ₜ[ℂ] Finsupp.single s₂ 1) =
      Finsupp.single (Fin.append s₁ s₂) 1 := by
  simp [bosonicTensorEquiv, finsuppTensorFinsupp'_single_tmul_single, occAppendEquiv]

private lemma permanent_blockDiag_wordAppend {m₁ k₁ m₂ k₂ n₁ n₂ : ℕ}
    (A : Matrix (Fin m₁) (Fin k₁) ℂ) (B : Matrix (Fin m₂) (Fin k₂) ℂ)
    (X₁ : Fin n₁ → Fin m₁) (X₂ : Fin n₂ → Fin m₂)
    (Y₁ : Fin n₁ → Fin k₁) (Y₂ : Fin n₂ → Fin k₂) :
    ((blockDiag A B).submatrix
        (Fin.append (Fin.castAdd m₂ ∘ X₁) (Fin.natAdd m₁ ∘ X₂))
        (Fin.append (Fin.castAdd k₂ ∘ Y₁) (Fin.natAdd k₁ ∘ Y₂))).permanent =
      (A.submatrix X₁ Y₁).permanent * (B.submatrix X₂ Y₂).permanent := by
  let X := Fin.append (Fin.castAdd m₂ ∘ X₁) (Fin.natAdd m₁ ∘ X₂)
  let Y := Fin.append (Fin.castAdd k₂ ∘ Y₁) (Fin.natAdd k₁ ∘ Y₂)
  rw [← Matrix.permanent_transpose ((blockDiag A B).submatrix X Y),
    ← Matrix.permanent_transpose (A.submatrix X₁ Y₁),
    ← Matrix.permanent_transpose (B.submatrix X₂ Y₂)]
  change ∑ σ : Equiv.Perm (Fin (n₁ + n₂)), ∏ i : Fin (n₁ + n₂), blockDiag A B (X i) (Y (σ i)) =
    (∑ σ₁ : Equiv.Perm (Fin n₁), ∏ i₁ : Fin n₁, A (X₁ i₁) (Y₁ (σ₁ i₁))) *
    (∑ σ₂ : Equiv.Perm (Fin n₂), ∏ i₂ : Fin n₂, B (X₂ i₂) (Y₂ (σ₂ i₂)))
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  let splitPerm : Equiv.Perm (Fin n₁) × Equiv.Perm (Fin n₂) → Equiv.Perm (Fin (n₁ + n₂)) :=
    fun p ↦ finSumFinEquiv.symm.trans ((Equiv.sumCongr p.1 p.2).trans finSumFinEquiv)
  have hsplit_castAdd : ∀ p (i₁ : Fin n₁),
      splitPerm p (Fin.castAdd n₂ i₁) = Fin.castAdd n₂ (p.1 i₁) := fun p i₁ ↦ by simp [splitPerm]
  have hsplit_natAdd : ∀ p (i₂ : Fin n₂),
      splitPerm p (Fin.natAdd n₁ i₂) = Fin.natAdd n₁ (p.2 i₂) := fun p i₂ ↦ by simp [splitPerm]
  let P : Equiv.Perm (Fin (n₁ + n₂)) → Prop := fun σ ↦
    (∀ i₁ : Fin n₁, (σ (Fin.castAdd n₂ i₁)).1 < n₁) ∧
    (∀ i₂ : Fin n₂, n₁ ≤ (σ (Fin.natAdd n₁ i₂)).1)
  have hzero_notP : ∀ σ : Equiv.Perm (Fin (n₁ + n₂)), ¬ P σ →
      ∏ i : Fin (n₁ + n₂), blockDiag A B (X i) (Y (σ i)) = 0 := by
    intro σ hnot
    rw [not_and_or] at hnot
    rcases hnot with ha | hb
    · push Not at ha; rcases ha with ⟨i₁, hi₁⟩
      refine Finset.prod_eq_zero (Finset.mem_univ (Fin.castAdd n₂ i₁)) ?_
      have hcast : σ (Fin.castAdd n₂ i₁) =
          Fin.natAdd n₁ ⟨(σ (Fin.castAdd n₂ i₁)).1 - n₁, by
            have := (σ (Fin.castAdd n₂ i₁)).2; omega⟩ := Fin.ext (by simp; omega)
      have hYeq : Y (σ (Fin.castAdd n₂ i₁)) =
          Fin.natAdd k₁ (Y₂ ⟨(σ (Fin.castAdd n₂ i₁)).1 - n₁, by
            have := (σ (Fin.castAdd n₂ i₁)).2; omega⟩) := by
        dsimp only [Y]; conv_lhs => rw [hcast]
        rw [Fin.append_right]; rfl
      simp [X, hYeq, blockDiag_castAdd_natAdd]
    · push Not at hb; rcases hb with ⟨i₂, hi₂⟩
      refine Finset.prod_eq_zero (Finset.mem_univ (Fin.natAdd n₁ i₂)) ?_
      have hcast : σ (Fin.natAdd n₁ i₂) =
          Fin.castAdd n₂ ⟨(σ (Fin.natAdd n₁ i₂)).1, hi₂⟩ := Fin.ext rfl
      have hYeq : Y (σ (Fin.natAdd n₁ i₂)) =
          Fin.castAdd k₂ (Y₁ ⟨(σ (Fin.natAdd n₁ i₂)).1, hi₂⟩) := by
        dsimp only [Y]; conv_lhs => rw [hcast]
        rw [Fin.append_left]; rfl
      simp [X, hYeq, blockDiag_natAdd_castAdd]
  have hsymm_lt : ∀ {σ : Equiv.Perm (Fin (n₁ + n₂))}, P σ →
      ∀ j₁ : Fin n₁, (σ.symm (Fin.castAdd n₂ j₁)).1 < n₁ := by
    intro σ h j₁; by_contra hge
    have h2' := h.2 ⟨(σ.symm (Fin.castAdd n₂ j₁)).1 - n₁, by
      have := (σ.symm (Fin.castAdd n₂ j₁)).2; omega⟩
    have heq : Fin.natAdd n₁ ⟨(σ.symm (Fin.castAdd n₂ j₁)).1 - n₁, by
        have := (σ.symm (Fin.castAdd n₂ j₁)).2; omega⟩ =
        σ.symm (Fin.castAdd n₂ j₁) := Fin.ext (by simp; omega)
    rw [heq, σ.apply_symm_apply] at h2'; simp only [Fin.val_castAdd] at h2'
    have := j₁.2; omega
  have hsymm_ge : ∀ {σ : Equiv.Perm (Fin (n₁ + n₂))}, P σ →
      ∀ j₂ : Fin n₂, n₁ ≤ (σ.symm (Fin.natAdd n₁ j₂)).1 := by
    intro σ h j₂; by_contra hlt
    have h1' := h.1 ⟨(σ.symm (Fin.natAdd n₁ j₂)).1, Nat.lt_of_not_le hlt⟩
    have heq : Fin.castAdd n₂ ⟨(σ.symm (Fin.natAdd n₁ j₂)).1, Nat.lt_of_not_le hlt⟩ =
        σ.symm (Fin.natAdd n₁ j₂) := Fin.ext rfl
    rw [heq, σ.apply_symm_apply] at h1'; simp at h1'
  classical
  rw [← Finset.sum_filter_of_ne (p := P) (fun σ _ hne ↦ by
    by_contra hnot; exact hne (hzero_notP σ hnot))]
  symm
  refine Finset.sum_nbij' (fun p ↦ splitPerm p)
    (fun σ ↦ if h : P σ then
      ({ toFun := fun i₁ ↦ ⟨(σ (Fin.castAdd n₂ i₁)).1, h.1 i₁⟩
         invFun := fun j₁ ↦ ⟨(σ.symm (Fin.castAdd n₂ j₁)).1, hsymm_lt h j₁⟩
         left_inv := fun i₁ ↦ Fin.ext (by
           have heq : Fin.castAdd n₂ ⟨(σ (Fin.castAdd n₂ i₁)).1, h.1 i₁⟩ =
               σ (Fin.castAdd n₂ i₁) := Fin.ext rfl
           simp [heq])
         right_inv := fun j₁ ↦ Fin.ext (by
           have heq : Fin.castAdd n₂ ⟨(σ.symm (Fin.castAdd n₂ j₁)).1, hsymm_lt h j₁⟩ =
               σ.symm (Fin.castAdd n₂ j₁) := Fin.ext rfl
           simp [heq]) },
       { toFun := fun i₂ ↦ ⟨(σ (Fin.natAdd n₁ i₂)).1 - n₁, by
           have := (σ (Fin.natAdd n₁ i₂)).2; have := h.2 i₂; omega⟩
         invFun := fun j₂ ↦ ⟨(σ.symm (Fin.natAdd n₁ j₂)).1 - n₁, by
           have := (σ.symm (Fin.natAdd n₁ j₂)).2; have := hsymm_ge h j₂; omega⟩
         left_inv := fun i₂ ↦ Fin.ext (by
           have h2' := h.2 i₂
           have heq : Fin.natAdd n₁ ⟨(σ (Fin.natAdd n₁ i₂)).1 - n₁, by
               have := (σ (Fin.natAdd n₁ i₂)).2; omega⟩ = σ (Fin.natAdd n₁ i₂) :=
             Fin.ext (by simp; omega)
           simp [heq])
         right_inv := fun j₂ ↦ Fin.ext (by
           have hge := hsymm_ge h j₂
           have heq : Fin.natAdd n₁ ⟨(σ.symm (Fin.natAdd n₁ j₂)).1 - n₁, by
               have := (σ.symm (Fin.natAdd n₁ j₂)).2; omega⟩ = σ.symm (Fin.natAdd n₁ j₂) :=
             Fin.ext (by simp; omega)
           simp [heq]) })
    else (1, 1))
    (fun p _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ⟨fun i₁ ↦ by rw [hsplit_castAdd]; exact (p.1 i₁).2,
       fun i₂ ↦ by rw [hsplit_natAdd]; simp⟩⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun p _ ↦ by
      have hcond : P (splitPerm p) :=
        ⟨fun i₁ ↦ by rw [hsplit_castAdd]; exact (p.1 i₁).2,
         fun i₂ ↦ by rw [hsplit_natAdd]; simp⟩
      simp only [hcond, ↓reduceDIte]
      ext i
      · simp [hsplit_castAdd]
      · simp [hsplit_natAdd])
    (fun σ hσ ↦ by
      have hP : P σ := (Finset.mem_filter.mp hσ).2
      simp only [hP, ↓reduceDIte]
      ext i
      refine Fin.addCases ?_ ?_ i
      · intro i₁; rw [hsplit_castAdd]; simp
      · intro i₂
        rw [hsplit_natAdd]; have := hP.2 i₂
        simp only [Fin.val_natAdd, Equiv.coe_fn_mk]; omega)
    (fun p _ ↦ by
      rw [Fin.prod_univ_add]
      congr 1
      · refine Finset.prod_congr rfl fun i₁ _ ↦ ?_
        rw [hsplit_castAdd]; simp [X, Y, blockDiag_castAdd_castAdd]
      · refine Finset.prod_congr rfl fun i₂ _ ↦ ?_
        rw [hsplit_natAdd]; simp [X, Y, blockDiag_natAdd_natAdd])

private lemma occOf_comp_finCast {m n₁ n₂ : ℕ} (X : Fin n₂ → Fin m) (h : n₁ = n₂) :
    (occOf (X ∘ Fin.cast h)).1 = (occOf X).1 := by
  funext j; simp only [occOf_val, Function.comp_apply]
  exact Finset.card_bij (fun i _ ↦ i.cast h) (fun i hi ↦ by simpa using hi)
    (fun _ _ _ _ heq ↦ Fin.ext (by simpa using congrArg Fin.val heq))
    (fun i hi ↦ ⟨i.cast h.symm, by simpa using hi, by ext; simp⟩)

/-- Bosonic amplitude factorizes multiplicatively across block-diagonal direct sums
$A \oplus B$ (`main.tex:419`). -/
theorem bosonicFockMap_blockDiag_single_apply {m₁ k₁ m₂ k₂ : ℕ}
    (A : Matrix (Fin m₁) (Fin k₁) ℂ) (B : Matrix (Fin m₂) (Fin k₂) ℂ)
    (s₁ : Fin m₁ → ℕ) (s₂ : Fin m₂ → ℕ) (t₁ : Fin k₁ → ℕ) (t₂ : Fin k₂ → ℕ) :
    bosonicFockMap (blockDiag A B) (Finsupp.single (Fin.append s₁ s₂) 1) (Fin.append t₁ t₂) =
      bosonicFockMap A (Finsupp.single s₁ 1) t₁ * bosonicFockMap B (Finsupp.single s₂ 1) t₂ := by
  set n₁ := ∑ i : Fin m₁, s₁ i
  set n₂ := ∑ i : Fin m₂, s₂ i
  set r₁ := ∑ j : Fin k₁, t₁ j
  set r₂ := ∑ j : Fin k₂, t₂ j
  have hsumS : ∑ i : Fin (m₁ + m₂), Fin.append s₁ s₂ i = n₁ + n₂ := by
    rw [Fin.sum_univ_add]; simp [n₁, n₂]
  have hsumT : ∑ j : Fin (k₁ + k₂), Fin.append t₁ t₂ j = r₁ + r₂ := by
    rw [Fin.sum_univ_add]; simp [r₁, r₂]
  rw [bosonicFockMap_single_apply, bosonicFockMap_single_apply, bosonicFockMap_single_apply]
  by_cases htot : r₁ + r₂ = n₁ + n₂
  · have htot' : ∑ j : Fin (k₁ + k₂), Fin.append t₁ t₂ j =
        ∑ i : Fin (m₁ + m₂), Fin.append s₁ s₂ i := by rw [hsumS, hsumT, htot]
    simp only [htot', ↓reduceDIte]
    rw [bosonicFock_amplitude_eq_permanent]
    let I₁ : Occupation m₁ n₁ := ⟨s₁, rfl⟩
    let I₂ : Occupation m₂ n₂ := ⟨s₂, rfl⟩
    let J₁ : Occupation k₁ r₁ := ⟨t₁, rfl⟩
    let J₂ : Occupation k₂ r₂ := ⟨t₂, rfl⟩
    let X : Fin (n₁ + n₂) → Fin (m₁ + m₂) :=
      Fin.append (Fin.castAdd m₂ ∘ canonicalWord I₁) (Fin.natAdd m₁ ∘ canonicalWord I₂)
    have hX : occOf (X ∘ Fin.cast hsumS) = ⟨Fin.append s₁ s₂, rfl⟩ := by
      apply Subtype.ext
      rw [occOf_comp_finCast, occOf_wordAppend, occOf_canonicalWord, occOf_canonicalWord]
    by_cases h1 : r₁ = n₁
    · have h2 : r₂ = n₂ := by omega
      have h1' : ∑ j, t₁ j = ∑ i, s₁ i := h1
      have h2' : ∑ j, t₂ j = ∑ i, s₂ i := h2
      simp only [h1', h2', ↓reduceDIte]
      rw [bosonicFock_amplitude_eq_permanent, bosonicFock_amplitude_eq_permanent]
      let J₁' : Occupation k₁ n₁ := ⟨t₁, h1'⟩
      let J₂' : Occupation k₂ n₂ := ⟨t₂, h2'⟩
      let Y' : Fin (n₁ + n₂) → Fin (k₁ + k₂) :=
        Fin.append (Fin.castAdd k₂ ∘ canonicalWord J₁') (Fin.natAdd k₁ ∘ canonicalWord J₂')
      have hY' : occOf (Y' ∘ Fin.cast hsumS) = ⟨Fin.append t₁ t₂, htot'⟩ := by
        apply Subtype.ext
        rw [occOf_comp_finCast, occOf_wordAppend, occOf_canonicalWord, occOf_canonicalWord]
      rw [← permanent_submatrix_eq_submatrixOcc (blockDiag A B) ⟨Fin.append s₁ s₂, rfl⟩
        ⟨Fin.append t₁ t₂, htot'⟩ (X ∘ Fin.cast hsumS) hX (Y' ∘ Fin.cast hsumS) hY']
      have hreidx : ((blockDiag A B).submatrix (X ∘ Fin.cast hsumS)
          (Y' ∘ Fin.cast hsumS)).permanent = ((blockDiag A B).submatrix X Y').permanent :=
        Matrix.permanent_submatrix_equiv ((blockDiag A B).submatrix X Y')
          (finCongr hsumS) (finCongr hsumS)
      rw [hreidx]
      have hperm_split := permanent_blockDiag_wordAppend A B
        (canonicalWord I₁) (canonicalWord I₂) (canonicalWord J₁') (canonicalWord J₂')
      rw [hperm_split, occFactorial_append, occFactorial_append]
      have hsqrt_split :
          (Real.sqrt (((occFactorial s₁ * occFactorial s₂ : ℕ) : ℝ) *
            ((occFactorial t₁ * occFactorial t₂ : ℕ) : ℝ)) : ℂ) =
          (Real.sqrt ((occFactorial s₁ : ℝ) * occFactorial t₁) : ℂ) *
            (Real.sqrt ((occFactorial s₂ : ℝ) * occFactorial t₂) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Real.sqrt_mul (by positivity)]
        congr 2; push_cast; ring
      rw [hsqrt_split, div_mul_div_comm]; rfl
    · have h1' : ∑ j, t₁ j ≠ ∑ i, s₁ i := h1
      simp only [h1', ↓reduceDIte, zero_mul]
      let Y₀ : Fin (r₁ + r₂) → Fin (k₁ + k₂) :=
        Fin.append (Fin.castAdd k₂ ∘ canonicalWord J₁) (Fin.natAdd k₁ ∘ canonicalWord J₂)
      let Y : Fin (n₁ + n₂) → Fin (k₁ + k₂) := Y₀ ∘ Fin.cast htot.symm
      have hY : occOf (Y ∘ Fin.cast hsumS) = ⟨Fin.append t₁ t₂, htot'⟩ := by
        apply Subtype.ext
        rw [occOf_comp_finCast, occOf_comp_finCast, occOf_wordAppend, occOf_canonicalWord,
          occOf_canonicalWord]
      rw [← permanent_submatrix_eq_submatrixOcc (blockDiag A B) ⟨Fin.append s₁ s₂, rfl⟩
        ⟨Fin.append t₁ t₂, htot'⟩ (X ∘ Fin.cast hsumS) hX (Y ∘ Fin.cast hsumS) hY]
      have hreidx : ((blockDiag A B).submatrix (X ∘ Fin.cast hsumS)
          (Y ∘ Fin.cast hsumS)).permanent = ((blockDiag A B).submatrix X Y).permanent :=
        Matrix.permanent_submatrix_equiv ((blockDiag A B).submatrix X Y)
          (finCongr hsumS) (finCongr hsumS)
      rw [hreidx]
      have hperm0 : ((blockDiag A B).submatrix X Y).permanent = 0 := by
        rw [← Matrix.permanent_transpose]
        refine Finset.sum_eq_zero fun σ _ ↦ ?_
        by_cases hlt : ∃ i₁ : Fin n₁, r₁ ≤ (σ (Fin.castAdd n₂ i₁)).1
        · rcases hlt with ⟨i₁, hi₁⟩
          refine Finset.prod_eq_zero (Finset.mem_univ (Fin.castAdd n₂ i₁)) ?_
          have hcast : (σ (Fin.castAdd n₂ i₁)).cast htot.symm =
              Fin.natAdd r₁ ⟨(σ (Fin.castAdd n₂ i₁)).1 - r₁, by
                have := (σ (Fin.castAdd n₂ i₁)).2; omega⟩ := Fin.ext (by simp; omega)
          have hYeq : Y (σ (Fin.castAdd n₂ i₁)) =
              Fin.natAdd k₁ (canonicalWord J₂ ⟨(σ (Fin.castAdd n₂ i₁)).1 - r₁, by
                have := (σ (Fin.castAdd n₂ i₁)).2; omega⟩) := by
            change Fin.append (Fin.castAdd k₂ ∘ canonicalWord J₁)
              (Fin.natAdd k₁ ∘ canonicalWord J₂) ((σ (Fin.castAdd n₂ i₁)).cast htot.symm) = _
            rw [hcast, Fin.append_right]; rfl
          simp [Matrix.submatrix_apply, X, hYeq, blockDiag_castAdd_natAdd]
        · push Not at hlt
          have hcard_le : n₁ ≤ r₁ := by
            let f : Fin n₁ → Fin r₁ := fun i₁ ↦ ⟨(σ (Fin.castAdd n₂ i₁)).1, hlt i₁⟩
            have hf : Function.Injective f := fun a b hab ↦
              Fin.castAdd_injective n₁ n₂ (σ.injective (Fin.ext (congrArg (Fin.val (n := r₁)) hab)))
            simpa using Fintype.card_le_of_injective f hf
          have hlt2 : ∃ i₂ : Fin n₂, (σ (Fin.natAdd n₁ i₂)).1 < r₁ := by
            by_contra hge
            push Not at hge
            let g : Fin n₂ → Fin r₂ := fun i₂ ↦
              ⟨(σ (Fin.natAdd n₁ i₂)).1 - r₁, by
                have := (σ (Fin.natAdd n₁ i₂)).2; have := hge i₂; omega⟩
            have hg : Function.Injective g := fun a b hab ↦ by
              have hga := hge a; have hgb := hge b
              have hv : (σ (Fin.natAdd n₁ a)).1 - r₁ = (σ (Fin.natAdd n₁ b)).1 - r₁ :=
                congrArg (Fin.val (n := r₂)) hab
              exact Fin.natAdd_injective n₂ n₁ (σ.injective (Fin.ext (by omega)))
            have hle2 : n₂ ≤ r₂ := by simpa using Fintype.card_le_of_injective g hg
            omega
          rcases hlt2 with ⟨i₂, hi₂⟩
          refine Finset.prod_eq_zero (Finset.mem_univ (Fin.natAdd n₁ i₂)) ?_
          have hcast : (σ (Fin.natAdd n₁ i₂)).cast htot.symm =
              Fin.castAdd r₂ ⟨(σ (Fin.natAdd n₁ i₂)).1, hi₂⟩ := Fin.ext rfl
          have hYeq : Y (σ (Fin.natAdd n₁ i₂)) =
              Fin.castAdd k₂ (canonicalWord J₁ ⟨(σ (Fin.natAdd n₁ i₂)).1, hi₂⟩) := by
            change Fin.append (Fin.castAdd k₂ ∘ canonicalWord J₁)
              (Fin.natAdd k₁ ∘ canonicalWord J₂) ((σ (Fin.natAdd n₁ i₂)).cast htot.symm) = _
            rw [hcast, Fin.append_left]; rfl
          simp [Matrix.submatrix_apply, X, hYeq, blockDiag_natAdd_castAdd]
      rw [hperm0, zero_div]
  · have htot' : ∑ j : Fin (k₁ + k₂), Fin.append t₁ t₂ j ≠
        ∑ i : Fin (m₁ + m₂), Fin.append s₁ s₂ i := by
      rw [hsumS, hsumT]; exact htot
    simp only [htot', ↓reduceDIte]
    by_cases h1 : r₁ = n₁
    · have h2' : ∑ j, t₂ j ≠ ∑ i, s₂ i := by change r₂ ≠ n₂; omega
      simp [h2']
    · have h1' : ∑ j, t₁ j ≠ ∑ i, s₁ i := h1
      simp [h1']

/-- **Proposition 3.2 (strong monoidality, `main.tex:415-420`)**: The bosonic Fock space functor
`bosonicFockFunctor` is strong monoidal, with $\mathcal{B}(A \oplus B) \cong \mathcal{B}(A)
\otimes \mathcal{B}(B)$. -/
@[expose] noncomputable def bosonicFockCoreMonoidal : bosonicFockFunctor.CoreMonoidal where
  εIso :=
    { hom := ModuleCat.ofHom (X := 𝟙_ (ModuleCat.{0} ℂ))
        (Y := bosonicFockFunctor.obj (𝟙_ MatPlus))
        (Finsupp.uniqueLinearEquiv ℂ ℂ (Fin.elim0 : Fin 0 → ℕ)).symm.toLinearMap
      inv := ModuleCat.ofHom (X := bosonicFockFunctor.obj (𝟙_ MatPlus))
        (Y := 𝟙_ (ModuleCat.{0} ℂ))
        (Finsupp.uniqueLinearEquiv ℂ ℂ (Fin.elim0 : Fin 0 → ℕ)).toLinearMap
      hom_inv_id := ModuleCat.hom_ext <| LinearMap.ext fun _ ↦
        (Finsupp.uniqueLinearEquiv ℂ ℂ (Fin.elim0 : Fin 0 → ℕ)).apply_symm_apply _
      inv_hom_id := ModuleCat.hom_ext <| LinearMap.ext fun _ ↦
        (Finsupp.uniqueLinearEquiv ℂ ℂ (Fin.elim0 : Fin 0 → ℕ)).symm_apply_apply _ }
  μIso m₁ m₂ :=
    { hom := ModuleCat.ofHom (X := bosonicFockFunctor.obj m₁ ⊗ bosonicFockFunctor.obj m₂)
        (Y := bosonicFockFunctor.obj (m₁ ⊗ m₂)) (bosonicTensorEquiv m₁.size m₂.size).toLinearMap
      inv := ModuleCat.ofHom (X := bosonicFockFunctor.obj (m₁ ⊗ m₂))
        (Y := bosonicFockFunctor.obj m₁ ⊗ bosonicFockFunctor.obj m₂)
        (bosonicTensorEquiv m₁.size m₂.size).symm.toLinearMap
      hom_inv_id := ModuleCat.hom_ext <| LinearMap.ext fun _ ↦
        (bosonicTensorEquiv m₁.size m₂.size).symm_apply_apply _
      inv_hom_id := ModuleCat.hom_ext <| LinearMap.ext fun _ ↦
        (bosonicTensorEquiv m₁.size m₂.size).apply_symm_apply _ }
  μIso_hom_natural_left f m₂ := by
    apply ModuleCat.hom_ext
    refine finsupp_tensor_linearMap_ext fun s₁ s₂ ↦ ?_
    change bosonicTensorEquiv _ m₂.size
        (bosonicFockMap f.toMatrix (Finsupp.single s₁ 1) ⊗ₜ[ℂ] Finsupp.single s₂ 1) =
      bosonicFockMap (blockDiag f.toMatrix 1)
        (bosonicTensorEquiv _ m₂.size (Finsupp.single s₁ 1 ⊗ₜ[ℂ] Finsupp.single s₂ 1))
    rw [bosonicTensorEquiv_single_tmul_single]
    ext t
    have ht : t = Fin.append (t ∘ Fin.castAdd m₂.size) (t ∘ Fin.natAdd _) := by
      funext i; refine Fin.addCases ?_ ?_ i <;> simp
    rw [ht, bosonicFockMap_blockDiag_single_apply, bosonicFockMap_one, LinearMap.id_apply]
    unfold bosonicTensorEquiv
    rw [LinearEquiv.trans_apply, Finsupp.domLCongr_apply, Finsupp.domCongr_apply]
    have hsymm : (occAppendEquiv _ m₂.size).symm
        (Fin.append (t ∘ Fin.castAdd m₂.size) (t ∘ Fin.natAdd _)) =
        (t ∘ Fin.castAdd m₂.size, t ∘ Fin.natAdd _) := by ext i <;> simp [occAppendEquiv]
    change (finsuppTensorFinsupp' ℂ _ _ (bosonicFockMap f.toMatrix (Finsupp.single s₁ 1) ⊗ₜ[ℂ]
      Finsupp.single s₂ 1)) ((occAppendEquiv _ m₂.size).symm _) = _
    rw [hsymm, finsuppTensorFinsupp'_apply_apply]
  μIso_hom_natural_right m₁ g := by
    apply ModuleCat.hom_ext
    refine finsupp_tensor_linearMap_ext fun s₁ s₂ ↦ ?_
    change bosonicTensorEquiv m₁.size _
        (Finsupp.single s₁ 1 ⊗ₜ[ℂ] bosonicFockMap g.toMatrix (Finsupp.single s₂ 1)) =
      bosonicFockMap (blockDiag 1 g.toMatrix)
        (bosonicTensorEquiv m₁.size _ (Finsupp.single s₁ 1 ⊗ₜ[ℂ] Finsupp.single s₂ 1))
    rw [bosonicTensorEquiv_single_tmul_single]
    ext t
    have ht : t = Fin.append (t ∘ Fin.castAdd _) (t ∘ Fin.natAdd m₁.size) := by
      funext i; refine Fin.addCases ?_ ?_ i <;> simp
    rw [ht, bosonicFockMap_blockDiag_single_apply, bosonicFockMap_one, LinearMap.id_apply]
    unfold bosonicTensorEquiv
    rw [LinearEquiv.trans_apply, Finsupp.domLCongr_apply, Finsupp.domCongr_apply]
    have hsymm : (occAppendEquiv m₁.size _).symm
        (Fin.append (t ∘ Fin.castAdd _) (t ∘ Fin.natAdd m₁.size)) =
        (t ∘ Fin.castAdd _, t ∘ Fin.natAdd m₁.size) := by ext i <;> simp [occAppendEquiv]
    change (finsuppTensorFinsupp' ℂ _ _ (Finsupp.single s₁ 1 ⊗ₜ[ℂ]
      bosonicFockMap g.toMatrix (Finsupp.single s₂ 1))) ((occAppendEquiv m₁.size _).symm _) = _
    rw [hsymm, finsuppTensorFinsupp'_apply_apply]
  associativity m₁ m₂ m₃ := by
    apply ModuleCat.hom_ext
    refine finsupp_tensor3_linearMap_ext fun s₁ s₂ s₃ ↦ ?_
    change bosonicFockMap (reindexMatrix (finAddAssocEquiv m₁.size m₂.size m₃.size))
        (bosonicTensorEquiv (m₁.size + m₂.size) m₃.size
          (bosonicTensorEquiv m₁.size m₂.size
            (Finsupp.single s₁ 1 ⊗ₜ[ℂ] Finsupp.single s₂ 1) ⊗ₜ[ℂ] Finsupp.single s₃ 1)) =
      bosonicTensorEquiv m₁.size (m₂.size + m₃.size)
        (Finsupp.single s₁ 1 ⊗ₜ[ℂ]
          bosonicTensorEquiv m₂.size m₃.size
            (Finsupp.single s₂ 1 ⊗ₜ[ℂ] Finsupp.single s₃ 1))
    rw [bosonicTensorEquiv_single_tmul_single, bosonicTensorEquiv_single_tmul_single,
      bosonicTensorEquiv_single_tmul_single, bosonicTensorEquiv_single_tmul_single,
      bosonicFockMap_reindexMatrix]
    congr 1
    funext i
    refine Fin.addCases ?_ (fun j ↦ Fin.addCases ?_ ?_ j) i
    · intro i₁
      have h := (finAddAssocEquiv m₁.size m₂.size m₃.size).symm_apply_eq.mpr
        (show Fin.castAdd (m₂.size + m₃.size) i₁ = finAddAssocEquiv m₁.size m₂.size m₃.size
            (Fin.castAdd m₃.size (Fin.castAdd m₂.size i₁)) from Fin.ext (by simp))
      simp [Function.comp_apply, h]
    · intro i₂
      have h := (finAddAssocEquiv m₁.size m₂.size m₃.size).symm_apply_eq.mpr
        (show Fin.natAdd m₁.size (Fin.castAdd m₃.size i₂) = finAddAssocEquiv m₁.size m₂.size m₃.size
            (Fin.castAdd m₃.size (Fin.natAdd m₁.size i₂)) from Fin.ext (by simp))
      simp [Function.comp_apply, h]
    · intro i₃
      have h := (finAddAssocEquiv m₁.size m₂.size m₃.size).symm_apply_eq.mpr
        (show Fin.natAdd m₁.size (Fin.natAdd m₂.size i₃) = finAddAssocEquiv m₁.size m₂.size m₃.size
            (Fin.natAdd (m₁.size + m₂.size) i₃) from Fin.ext (by simp; omega))
      simp [Function.comp_apply, h]
  left_unitality m := by
    apply ModuleCat.hom_ext
    refine finsupp_left_scalar_tensor_ext fun s ↦ ?_
    change (1 : ℂ) • Finsupp.single s 1 =
      bosonicFockMap (reindexMatrix (finZeroAddEquiv m.size))
        (bosonicTensorEquiv 0 m.size
          ((Finsupp.uniqueLinearEquiv ℂ ℂ (Fin.elim0 : Fin 0 → ℕ)).symm (1 : ℂ) ⊗ₜ[ℂ]
            Finsupp.single s 1))
    rw [Finsupp.uniqueLinearEquiv_symm_apply, bosonicTensorEquiv_single_tmul_single,
      bosonicFockMap_reindexMatrix, one_smul]
    congr 1
    funext i
    have h : (finZeroAddEquiv m.size).symm i = Fin.natAdd 0 i :=
      (finZeroAddEquiv m.size).symm_apply_eq.mpr (Fin.ext (by simp))
    change s i = Fin.append Fin.elim0 s ((finZeroAddEquiv m.size).symm i)
    rw [h, Fin.append_right]
  right_unitality m := by
    apply ModuleCat.hom_ext
    refine finsupp_right_scalar_tensor_ext fun s ↦ ?_
    change (1 : ℂ) • Finsupp.single s 1 =
      bosonicFockMap (1 : Matrix (Fin (m.size + 0)) (Fin m.size) ℂ)
        (bosonicTensorEquiv m.size 0
          (Finsupp.single s 1 ⊗ₜ[ℂ]
            (Finsupp.uniqueLinearEquiv ℂ ℂ (Fin.elim0 : Fin 0 → ℕ)).symm (1 : ℂ)))
    rw [Finsupp.uniqueLinearEquiv_symm_apply, bosonicTensorEquiv_single_tmul_single, one_smul]
    have happ : Fin.append s (Fin.elim0 : Fin 0 → ℕ) = s := by
      funext i
      have hi : i = Fin.castAdd 0 (i : Fin m.size) := Fin.ext rfl
      rw [hi, Fin.append_left]
      exact congrArg s (Fin.ext rfl)
    rw [happ]
    have hone : bosonicFockMap (1 : Matrix (Fin (m.size + 0)) (Fin m.size) ℂ)
        (Finsupp.single s 1) = Finsupp.single s 1 := by
      simpa using LinearMap.congr_fun (bosonicFockMap_one m.size) (Finsupp.single s 1)
    rw [hone]

/-- Strong monoidal functor instance for `bosonicFockFunctor` (**Proposition 3.2**). -/
noncomputable instance instMonoidalBosonicFockFunctor : bosonicFockFunctor.Monoidal :=
  bosonicFockCoreMonoidal.toMonoidal

/-! ### Definitions 3.1 & 3.2, Theorem 3.1, and Born-Rule Normalization -/

/-- **Definition 3.1 (`main.tex:428-434`)**: Functorial-model transition probability
$P_c^{\mathcal{B}}(J \mid I) = |\langle J | \mathcal{B}(\mathcal{U}(c)) | I \rangle|^2$. -/
noncomputable def functorialProb {m n : ℕ} (c : loModes m ⟶ loModes m)
    (I J : Occupation m n) : ℝ :=
  ‖bosonicAmplitude (loMatrix c) I J‖ ^ 2

/-- **Definition 3.2 (`main.tex:439-449`)**: Aaronson–Arkhipov permanent-model transition
probability $P_c(J \mid I) = \frac{1}{N_I N_J} |\mathrm{Perm}(\mathcal{U}(c)_{I, J})|^2$. -/
noncomputable def permanentProb {m n : ℕ} (c : loModes m ⟶ loModes m)
    (I J : Occupation m n) : ℝ :=
  (1 / ((occFactorial I.1 : ℝ) * (occFactorial J.1 : ℝ))) *
    ‖(submatrixOcc (loMatrix c) I J).permanent‖ ^ 2

/-- **Theorem 3.1 (`main.tex:453-457`)**: The functorial model of linear optics is equivalent to
the Aaronson–Arkhipov permanent model for every linear optical circuit $c : m \to m$ and all
occupation states $I, J \in \Phi_{m, n}$. -/
theorem functorialModel_eq_permanentModel {m n : ℕ} (c : loModes m ⟶ loModes m)
    (I J : Occupation m n) :
    functorialProb c I J = permanentProb c I J := by
  unfold functorialProb permanentProb
  rw [bosonicFock_amplitude_eq_permanent, norm_div, div_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
  ring

/-- Born-rule probability conservation for every $m \times m$ unitary matrix $U$:
$\sum_{J \in \Phi_{m, n}} |\langle J | \mathcal{B}_n(U) | I \rangle|^2 = 1$. -/
theorem sum_norm_sq_bosonicAmplitude_eq_one {m n : ℕ} {U : Matrix (Fin m) (Fin m) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin m) ℂ) (I : Occupation m n) :
    ∑ J : Occupation m n, ‖bosonicAmplitude U I J‖ ^ 2 = 1 := by
  let v : FreeFockSector m n := freeFockSectorMap U n (alphaDagger m n (Finsupp.single I 1))
  have hv_symm : ∀ (Y : Fin n → Fin m) (σ : Equiv.Perm (Fin n)), v (Y ∘ σ) = v Y := by
    intro Y σ
    dsimp only [v]
    rw [alphaDagger_single, map_smul, map_sum, Finsupp.smul_apply, bosonic_finsupp_sum_apply,
      Finsupp.smul_apply, bosonic_finsupp_sum_apply]
    congr 1
    let eX : { X : Fin n → Fin m // occOf X = I } ≃ { X : Fin n → Fin m // occOf X = I } :=
      { toFun := fun ⟨X, hX⟩ ↦ ⟨X ∘ ⇑σ, by rw [occOf_comp_perm, hX]⟩
        invFun := fun ⟨X, hX⟩ ↦ ⟨X ∘ ⇑(σ⁻¹), by rw [occOf_comp_perm, hX]⟩
        left_inv := fun ⟨X, _⟩ ↦ Subtype.ext (by funext i; simp)
        right_inv := fun ⟨X, _⟩ ↦ Subtype.ext (by funext i; simp) }
    rw [← Equiv.sum_comp eX]
    refine Finset.sum_congr rfl fun X _ ↦ ?_
    rw [freeFockSectorMap_single_apply, freeFockSectorMap_single_apply]
    exact Equiv.prod_comp σ (fun i ↦ U (X.1 i) (Y i))
  have hv_fiber : ∀ (J : Occupation m n),
      ‖bosonicAmplitude U I J‖ ^ 2 =
        ∑ Y : { Y : Fin n → Fin m // occOf Y = J }, ‖v Y.1‖ ^ 2 := by
    intro J
    have hamp : bosonicAmplitude U I J =
        (Real.sqrt ((occFactorial J.1 : ℝ) / (n.factorial : ℝ)) : ℂ) *
          (Fintype.card { Y : Fin n → Fin m // occOf Y = J } : ℂ) * v (canonicalWord J) := by
      unfold bosonicAmplitude bosonicSectorMap
      change alphaMap m n v J = _
      have hv_exp : v = ∑ Y : Fin n → Fin m, v Y • Finsupp.single Y 1 := by
        ext Y
        rw [bosonic_finsupp_sum_apply, Finset.sum_eq_single Y]
        · simp
        · intro Z _ hZ; simp [hZ]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      conv_lhs => rw [hv_exp]
      rw [map_sum, bosonic_finsupp_sum_apply]
      simp only [map_smul, alphaMap_single, Finsupp.smul_apply, smul_eq_mul]
      have hfilt : ∑ Y : Fin n → Fin m,
          v Y * ((Real.sqrt ((occFactorial (occOf Y).1 : ℝ) / (n.factorial : ℝ)) : ℂ) *
            Finsupp.single (occOf Y) (1 : ℂ) J) =
          ∑ Y ∈ Finset.univ.filter (fun Y : Fin n → Fin m ↦ occOf Y = J),
            (Real.sqrt ((occFactorial J.1 : ℝ) / (n.factorial : ℝ)) : ℂ) * v (canonicalWord J) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun Y _ ↦ ?_
        by_cases hYJ : occOf Y = J
        · simp only [hYJ, ↓reduceIte, Finsupp.single_eq_same, mul_one]
          rcases (occOf_eq_iff_exists_perm (canonicalWord J) Y).mp
            ((occOf_canonicalWord J).trans hYJ.symm) with ⟨σ, rfl⟩
          rw [hv_symm, mul_comm]
        · simp [hYJ]
      rw [hfilt, Finset.sum_const, nsmul_eq_mul, ← Fintype.card_subtype]
      ring
    rw [hamp, norm_mul, norm_mul, mul_pow, mul_pow, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity),
      Complex.norm_natCast]
    have hcardJ : (Fintype.card { Y : Fin n → Fin m // occOf Y = J } : ℝ) *
        (occFactorial J.1 : ℝ) = (n.factorial : ℝ) := by
      exact_mod_cast card_occFiber_mul_occFactorial J
    have hnf_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hconst : ∑ Y : { Y : Fin n → Fin m // occOf Y = J }, ‖v Y.1‖ ^ 2 =
        (Fintype.card { Y : Fin n → Fin m // occOf Y = J } : ℝ) * ‖v (canonicalWord J)‖ ^ 2 := by
      have hterm : ∀ Y : { Y : Fin n → Fin m // occOf Y = J },
          ‖v Y.1‖ ^ 2 = ‖v (canonicalWord J)‖ ^ 2 := by
        intro Y
        rcases (occOf_eq_iff_exists_perm (canonicalWord J) Y.1).mp
          ((occOf_canonicalWord J).trans Y.2.symm) with ⟨σ, hσ⟩
        rw [hσ, hv_symm]
      rw [Finset.sum_congr rfl (fun Y _ ↦ hterm Y), Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
    rw [hconst]
    have hcoeff : ((occFactorial J.1 : ℝ) / (n.factorial : ℝ)) *
        (Fintype.card { Y : Fin n → Fin m // occOf Y = J } : ℝ) ^ 2 =
        (Fintype.card { Y : Fin n → Fin m // occOf Y = J } : ℝ) := by
      calc
        ((occFactorial J.1 : ℝ) / (n.factorial : ℝ)) *
            (Fintype.card { Y : Fin n → Fin m // occOf Y = J } : ℝ) ^ 2
            = ((Fintype.card { Y : Fin n → Fin m // occOf Y = J } : ℝ) *
                (occFactorial J.1 : ℝ)) / (n.factorial : ℝ) *
              (Fintype.card { Y : Fin n → Fin m // occOf Y = J } : ℝ) := by ring
        _ = ((n.factorial : ℝ) / (n.factorial : ℝ)) *
              (Fintype.card { Y : Fin n → Fin m // occOf Y = J } : ℝ) := by rw [hcardJ]
        _ = (Fintype.card { Y : Fin n → Fin m // occOf Y = J } : ℝ) := by
              rw [div_self hnf_ne, one_mul]
    rw [hcoeff]
  simp_rw [hv_fiber]
  have hpart : ∑ J : Occupation m n, ∑ Y : { Y : Fin n → Fin m // occOf Y = J }, ‖v Y.1‖ ^ 2 =
      ∑ Y : Fin n → Fin m, ‖v Y‖ ^ 2 := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := occOf)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    exact (Finset.sum_subtype (Finset.univ.filter fun Y : Fin n → Fin m ↦ occOf Y = J)
      (p := fun Y : Fin n → Fin m ↦ occOf Y = J) (fun _ ↦ by simp) (fun Y ↦ ‖v Y‖ ^ 2)).symm
  rw [hpart]
  have hnorm_eq : ((∑ Y : Fin n → Fin m, ‖v Y‖ ^ 2 : ℝ) : ℂ) = 1 := by
    push_cast
    have hmul_conj : ∀ z : ℂ, (‖z‖ : ℂ) ^ 2 = z * (starRingEnd ℂ) z := by
      intro z
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    simp_rw [hmul_conj]
    have hvY : ∀ Y : Fin n → Fin m, v Y =
        (Real.sqrt ((occFactorial I.1 : ℝ) / (n.factorial : ℝ)) : ℂ) *
          ∑ X : { X : Fin n → Fin m // occOf X = I }, ∏ i : Fin n, U (X.1 i) (Y i) := by
      intro Y
      dsimp only [v]
      rw [alphaDagger_single, map_smul, map_sum, Finsupp.smul_apply, bosonic_finsupp_sum_apply,
        smul_eq_mul]
      congr 1
      refine Finset.sum_congr rfl fun X _ ↦ freeFockSectorMap_single_apply U n X.1 Y
    simp_rw [hvY, map_mul, Complex.conj_ofReal, map_sum]
    have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
    have hortho : ∀ X₁ X₂ : Fin n → Fin m,
        ∑ Y : Fin n → Fin m,
          (∏ i : Fin n, U (X₁ i) (Y i)) * (starRingEnd ℂ) (∏ i : Fin n, U (X₂ i) (Y i)) =
        if X₁ = X₂ then 1 else 0 := by
      intro X₁ X₂
      have hprod : ∀ Y : Fin n → Fin m,
          (∏ i : Fin n, U (X₁ i) (Y i)) * (starRingEnd ℂ) (∏ i : Fin n, U (X₂ i) (Y i)) =
          ∏ i : Fin n, U (X₁ i) (Y i) * Uᴴ (Y i) (X₂ i) := by
        intro Y
        rw [map_prod, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        simp [Matrix.conjTranspose_apply]
      simp_rw [hprod]
      have hps : ∏ i : Fin n, ∑ y : Fin m, U (X₁ i) y * Uᴴ y (X₂ i) =
          ∑ Y : Fin n → Fin m, ∏ i : Fin n, U (X₁ i) (Y i) * Uᴴ (Y i) (X₂ i) :=
        Fintype.prod_sum (fun i y ↦ U (X₁ i) y * Uᴴ y (X₂ i))
      rw [← hps]
      have hmat : ∀ i : Fin n,
          ∑ y : Fin m, U (X₁ i) y * Uᴴ y (X₂ i) =
            (1 : Matrix (Fin m) (Fin m) ℂ) (X₁ i) (X₂ i) := by
        intro i
        change (U * Uᴴ) (X₁ i) (X₂ i) = _
        rw [hUU]
      simp_rw [hmat, Matrix.one_apply]
      by_cases hX : X₁ = X₂
      · subst hX; simp
      · simp only [hX, ↓reduceIte]
        have hex : ∃ i : Fin n, X₁ i ≠ X₂ i := by
          by_contra h; push Not at h; exact hX (funext h)
        rcases hex with ⟨i, hi⟩
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    have hsq : (Real.sqrt ((occFactorial I.1 : ℝ) / (n.factorial : ℝ)) : ℂ) *
        (Real.sqrt ((occFactorial I.1 : ℝ) / (n.factorial : ℝ)) : ℂ) =
        ((occFactorial I.1 : ℂ) / (n.factorial : ℂ)) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
      push_cast; rfl
    calc
      ∑ Y : Fin n → Fin m,
          ((Real.sqrt ((occFactorial I.1 : ℝ) / (n.factorial : ℝ)) : ℂ) *
            ∑ X : { X : Fin n → Fin m // occOf X = I }, ∏ i : Fin n, U (X.1 i) (Y i)) *
          ((Real.sqrt ((occFactorial I.1 : ℝ) / (n.factorial : ℝ)) : ℂ) *
            ∑ X : { X : Fin n → Fin m // occOf X = I },
              (starRingEnd ℂ) (∏ i : Fin n, U (X.1 i) (Y i)))
          = ((Real.sqrt ((occFactorial I.1 : ℝ) / (n.factorial : ℝ)) : ℂ) *
              (Real.sqrt ((occFactorial I.1 : ℝ) / (n.factorial : ℝ)) : ℂ)) *
            ∑ Y : Fin n → Fin m,
              (∑ X₁ : { X : Fin n → Fin m // occOf X = I }, ∏ i : Fin n, U (X₁.1 i) (Y i)) *
              (∑ X₂ : { X : Fin n → Fin m // occOf X = I },
                (starRingEnd ℂ) (∏ i : Fin n, U (X₂.1 i) (Y i))) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun Y _ ↦ by ring
      _ = ((occFactorial I.1 : ℂ) / (n.factorial : ℂ)) *
            ∑ X₁ : { X : Fin n → Fin m // occOf X = I },
              ∑ X₂ : { X : Fin n → Fin m // occOf X = I },
                ∑ Y : Fin n → Fin m,
                  (∏ i : Fin n, U (X₁.1 i) (Y i)) *
                    (starRingEnd ℂ) (∏ i : Fin n, U (X₂.1 i) (Y i)) := by
              rw [hsq]
              congr 1
              simp_rw [Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun X₁ _ ↦ ?_
              rw [Finset.sum_comm]
      _ = ((occFactorial I.1 : ℂ) / (n.factorial : ℂ)) *
            (Fintype.card { X : Fin n → Fin m // occOf X = I } : ℂ) := by
              congr 1
              simp_rw [hortho]
              have hinner : ∀ X₁ : { X : Fin n → Fin m // occOf X = I },
                  ∑ X₂ : { X : Fin n → Fin m // occOf X = I },
                    (if X₁.1 = X₂.1 then (1 : ℂ) else 0) = 1 := by
                intro X₁
                rw [Finset.sum_eq_single X₁]
                · simp
                · intro X₂ _ hne
                  have hne' : X₁.1 ≠ X₂.1 := fun h ↦ hne (Subtype.ext h.symm)
                  simp [hne']
                · intro hm; exact (hm (Finset.mem_univ _)).elim
              simp [hinner]
      _ = 1 := by
              have hcardI : (Fintype.card { X : Fin n → Fin m // occOf X = I } : ℂ) *
                  (occFactorial I.1 : ℂ) = (n.factorial : ℂ) := by
                exact_mod_cast card_occFiber_mul_occFactorial I
              have hnf_ne : (n.factorial : ℂ) ≠ 0 :=
                Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
              calc
                ((occFactorial I.1 : ℂ) / (n.factorial : ℂ)) *
                    (Fintype.card { X : Fin n → Fin m // occOf X = I } : ℂ)
                    = ((Fintype.card { X : Fin n → Fin m // occOf X = I } : ℂ) *
                        (occFactorial I.1 : ℂ)) / (n.factorial : ℂ) := by ring
                _ = (n.factorial : ℂ) / (n.factorial : ℂ) := by rw [hcardI]
                _ = 1 := div_self hnf_ne
  exact_mod_cast hnorm_eq

/-- Born-rule probability conservation for any linear optical circuit $c : m \to m$:
$\sum_{J \in \Phi_{m, n}} P_c^{\mathcal{B}}(J \mid I) = 1$. -/
theorem sum_functorialProb_eq_one {m n : ℕ} (c : loModes m ⟶ loModes m) (I : Occupation m n) :
    ∑ J : Occupation m n, functorialProb c I J = 1 :=
  sum_norm_sq_bosonicAmplitude_eq_one (loMatrix_mem_unitaryGroup c) I

/-! ### Example 3.1: Hong–Ou–Mandel Effect (`main.tex:474-487`) -/

/-- Two-photon occupation state $(2, 0) \in \Phi_{2, 2}$. -/
def occ20 : Occupation 2 2 := ⟨![2, 0], by decide⟩

/-- Two-photon occupation state $(1, 1) \in \Phi_{2, 2}$. -/
def occ11 : Occupation 2 2 := ⟨![1, 1], by decide⟩

/-- Two-photon occupation state $(0, 2) \in \Phi_{2, 2}$. -/
def occ02 : Occupation 2 2 := ⟨![0, 2], by decide⟩

/-- Unscaled beam splitter permanents (`main.tex:480-482`):
$\mathrm{Perm}\begin{pmatrix} i & i \\ 1 & 1 \end{pmatrix} = 2i$,
$\mathrm{Perm}\begin{pmatrix} i & 1 \\ 1 & i \end{pmatrix} = 0$,
$\mathrm{Perm}\begin{pmatrix} 1 & 1 \\ i & i \end{pmatrix} = 2i$. -/
theorem hom_unscaled_permanents :
    (Matrix.of ![![Complex.I, Complex.I], ![(1 : ℂ), 1]]).permanent = 2 * Complex.I ∧
    (Matrix.of ![![Complex.I, (1 : ℂ)], ![1, Complex.I]]).permanent = 0 ∧
    (Matrix.of ![![(1 : ℂ), 1], ![Complex.I, Complex.I]]).permanent = 2 * Complex.I := by
  refine ⟨?_, ?_, ?_⟩
  · rw [PaperLib.Matrix.permanent_fin_two]; simp; ring
  · rw [PaperLib.Matrix.permanent_fin_two]; simp [Complex.I_mul_I]
  · rw [PaperLib.Matrix.permanent_fin_two]; simp; ring

/-- **Example 3.1 (Hong–Ou–Mandel amplitudes, `main.tex:474-487`)**: On input $(1, 1)$, the
2-mode beam splitter $\mathtt{BS}$ has transition amplitudes $i/\sqrt{2}$ to $(2, 0)$, $0$ to
$(1, 1)$ (bosonic bunching), and $i/\sqrt{2}$ to $(0, 2)$. -/
theorem hom_bs_amplitudes :
    bosonicAmplitude bsMatrix occ11 occ20 = Complex.I / (Real.sqrt 2 : ℂ) ∧
    bosonicAmplitude bsMatrix occ11 occ11 = 0 ∧
    bosonicAmplitude bsMatrix occ11 occ02 = Complex.I / (Real.sqrt 2 : ℂ) := by
  have hocc11 : occFactorial occ11.1 = 1 := by
    rw [occFactorial_eq, Fin.prod_univ_two]; decide
  have hocc20 : occFactorial occ20.1 = 2 := by
    rw [occFactorial_eq, Fin.prod_univ_two]; decide
  have hocc02 : occFactorial occ02.1 = 2 := by
    rw [occFactorial_eq, Fin.prod_univ_two]; decide
  have hw11 : occOf (![0, 1] : Fin 2 → Fin 2) = occ11 := by
    apply Subtype.ext; funext j; fin_cases j <;> decide
  have hw20 : occOf (![0, 0] : Fin 2 → Fin 2) = occ20 := by
    apply Subtype.ext; funext j; fin_cases j <;> decide
  have hw02 : occOf (![1, 1] : Fin 2 → Fin 2) = occ02 := by
    apply Subtype.ext; funext j; fin_cases j <;> decide
  have hinvsq : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, ← sq, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [bosonicFock_amplitude_eq_permanent,
      ← permanent_submatrix_eq_submatrixOcc bsMatrix occ11 occ20 ![0, 1] hw11 ![0, 0] hw20,
      hocc11, hocc20]
    simp only [PaperLib.Matrix.permanent_fin_two, Matrix.submatrix_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, bsMatrix_apply, Fin.isValue, ↓reduceIte, Fin.reduceEq, mul_one,
      Nat.cast_one, Nat.cast_ofNat, one_mul]
    calc
      ((Real.sqrt 2 : ℂ)⁻¹ * Complex.I * (Real.sqrt 2 : ℂ)⁻¹ +
          (Real.sqrt 2 : ℂ)⁻¹ * ((Real.sqrt 2 : ℂ)⁻¹ * Complex.I)) / (Real.sqrt 2 : ℂ)
          = (2 * (((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹)) * Complex.I) /
              (Real.sqrt 2 : ℂ) := by ring
      _ = (2 * (2 : ℂ)⁻¹ * Complex.I) / (Real.sqrt 2 : ℂ) := by rw [hinvsq]
      _ = Complex.I / (Real.sqrt 2 : ℂ) := by norm_num
  · rw [bosonicFock_amplitude_eq_permanent,
      ← permanent_submatrix_eq_submatrixOcc bsMatrix occ11 occ11 ![0, 1] hw11 ![0, 1] hw11,
      hocc11]
    simp only [PaperLib.Matrix.permanent_fin_two, Matrix.submatrix_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, bsMatrix_apply, Fin.isValue, ↓reduceIte, Fin.reduceEq, mul_one]
    have hnum : (Real.sqrt 2 : ℂ)⁻¹ * Complex.I * ((Real.sqrt 2 : ℂ)⁻¹ * Complex.I) +
        (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = 0 := by
      calc
        _ = ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) * (Complex.I * Complex.I + 1) := by ring
        _ = 0 := by rw [Complex.I_mul_I]; ring
    rw [hnum, zero_div]
  · rw [bosonicFock_amplitude_eq_permanent,
      ← permanent_submatrix_eq_submatrixOcc bsMatrix occ11 occ02 ![0, 1] hw11 ![1, 1] hw02,
      hocc11, hocc02]
    simp only [PaperLib.Matrix.permanent_fin_two, Matrix.submatrix_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, bsMatrix_apply, Fin.isValue, ↓reduceIte, Fin.reduceEq, mul_one,
      Nat.cast_one, Nat.cast_ofNat, one_mul]
    calc
      ((Real.sqrt 2 : ℂ)⁻¹ * ((Real.sqrt 2 : ℂ)⁻¹ * Complex.I) +
          (Real.sqrt 2 : ℂ)⁻¹ * Complex.I * (Real.sqrt 2 : ℂ)⁻¹) / (Real.sqrt 2 : ℂ)
          = (2 * (((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹)) * Complex.I) /
              (Real.sqrt 2 : ℂ) := by ring
      _ = (2 * (2 : ℂ)⁻¹ * Complex.I) / (Real.sqrt 2 : ℂ) := by rw [hinvsq]
      _ = Complex.I / (Real.sqrt 2 : ℂ) := by norm_num

/-- **Example 3.1 (Hong–Ou–Mandel probabilities, `main.tex:483-486`)**: For the 2-mode beam
splitter circuit `embedTopTwo 0 bsGate`, the probabilities on input $(1, 1)$ are $1/2$ for
$(2, 0)$, $0$ for $(1, 1)$, and $1/2$ for $(0, 2)$. -/
theorem hom_bs_probs :
    let c : loModes 2 ⟶ loModes 2 := embedTopTwo 0 bsGate
    functorialProb c occ11 occ20 = 1 / 2 ∧
    functorialProb c occ11 occ11 = 0 ∧
    functorialProb c occ11 occ02 = 1 / 2 := by
  intro c
  have hc : loMatrix c = bsMatrix := by
    change loMatrix (embedTopTwo 0 bsGate) = bsMatrix
    rw [loMatrix_embedTopTwo, classicalInterp_map_bsGate]
    ext i j
    have hi : i = Fin.natAdd 0 i := Fin.ext (by simp)
    have hj : j = Fin.natAdd 0 j := Fin.ext (by simp)
    conv_lhs => rw [hi, hj]
    exact blockDiag_natAdd_natAdd _ _ i j
  rcases hom_bs_amplitudes with ⟨h20, h11, h02⟩
  refine ⟨?_, ?_, ?_⟩
  · unfold functorialProb
    rw [hc, h20, norm_div, Complex.norm_I, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  · unfold functorialProb
    rw [hc, h11, norm_zero, zero_pow (by norm_num)]
  · unfold functorialProb
    rw [hc, h02, norm_div, Complex.norm_I, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow, one_pow, Real.sq_sqrt (by norm_num)]

end Papers.arxiv_2204_12985
