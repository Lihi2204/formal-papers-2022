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

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.LinearAlgebra.DirectSum.Finsupp
public import Mathlib.LinearAlgebra.Finsupp.Pi
public import Papers.arxiv_2204_12985.LinearOptics

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Free Fock Space and Occupation-Number Combinatorics (Section 3 of arXiv:2204.12985)

This module formalizes the first half of Section 3 of arXiv:2204.12985:
* The free (distinguishable-particle) Fock space $\mathcal{F}(\mathbb{C}^m) =
  \bigoplus_{n=0}^\infty (\mathbb{C}^m)^{\otimes n} \cong \mathbb{C}([m]^*)$ and its functorial
  action $\mathcal{F} : \mathbf{Mat}_\oplus \to \mathbf{Vect}_\otimes$ (`freeFockFunctor`).
* **Proposition 3.1** (`instLaxMonoidalFreeFockFunctor`, `freeFock_laxMonoidal_μ_not_surjective`,
  `not_nonempty_freeFock_monoidal`): $\mathcal{F}$ is a lax monoidal functor via word
  concatenation, whereas strong monoidality ($\mathcal{F}(A \oplus B) \cong
  \mathcal{F}(A) \otimes \mathcal{F}(B)$, `main.tex:383`) is disproved by comparing the
  simultaneous $(a \cdot b)$-eigenspaces of $\mathrm{diag}(a, b)$ on $\mathcal{F}(1) \otimes
  \mathcal{F}(1)$ (1-dimensional) and $\mathcal{F}(2)$ (at least 2-dimensional).
* Occupation-number combinatorics (`Occupation`, `occOf`, `occFactorial`, `canonicalWord`,
  `card_occupation`, `sum_perm_comp_eq_occFactorial_mul_sum_fiber`,
  `card_occFiber_mul_occFactorial`) supporting bosonic Fock space and permanents in
  `FockPermanent.lean`.

## Main definitions

* `Papers.arxiv_2204_12985.FreeFockSector`, `FreeFock`, `freeFockSectorMap`, `freeFockMap`,
  `freeFockFunctor`: free Fock space and its lax monoidal functor structure.
* `Papers.arxiv_2204_12985.Occupation`, `occOf`, `occFactorial`, `canonicalWord`:
  occupation-number vectors $\Phi_{m, n}$ and canonical monotone word representatives.

## Main results

* `Papers.arxiv_2204_12985.instLaxMonoidalFreeFockFunctor`: repaired lax monoidal structure
  for Proposition 3.1.
* `Papers.arxiv_2204_12985.not_nonempty_freeFock_monoidal`: disproof of strong monoidality
  of $\mathcal{F}$ (`main.tex:383`).
* `Papers.arxiv_2204_12985.card_occupation`: $|\Phi_{m+1, n}| = \binom{m + n}{n}$.
* `Papers.arxiv_2204_12985.sum_perm_comp_eq_occFactorial_mul_sum_fiber` and
  `card_occFiber_mul_occFactorial`: orbit-stabilizer fiber identities.
-/

public section

open CategoryTheory MonoidalCategory
open scoped Matrix TensorProduct

namespace Papers.arxiv_2204_12985

/-! ### Reusable `Finsupp` Tensor-Product Extensionality Helpers -/

private lemma finsupp_sum_apply {α ι M : Type*} [AddCommMonoid M]
    (s : Finset ι) (f : ι → (α →₀ M)) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  simp

/-- Extensionality for `ℂ`-linear maps out of `(α →₀ ℂ) ⊗[ℂ] (β →₀ ℂ)` on basis tensors
`single a 1 ⊗ₜ single b 1`. -/
theorem finsupp_tensor_linearMap_ext {α β M : Type*} [AddCommGroup M] [Module ℂ M]
    {f g : ((α →₀ ℂ) ⊗[ℂ] (β →₀ ℂ)) →ₗ[ℂ] M}
    (h : ∀ a b, f (Finsupp.single a 1 ⊗ₜ[ℂ] Finsupp.single b 1) =
      g (Finsupp.single a 1 ⊗ₜ[ℂ] Finsupp.single b 1)) : f = g := by
  apply TensorProduct.ext'
  intro v₁ v₂
  induction v₁ using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [TensorProduct.add_tmul, hx, hy]
  | single a c₁ =>
    induction v₂ using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [TensorProduct.tmul_add, hx, hy]
    | single b c₂ =>
      have h1 : Finsupp.single a c₁ = c₁ • Finsupp.single a 1 := by simp [Finsupp.smul_single]
      have h2 : Finsupp.single b c₂ = c₂ • Finsupp.single b 1 := by simp [Finsupp.smul_single]
      rw [h1, h2, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, map_smul, map_smul,
        map_smul, map_smul, h a b]

/-- Extensionality for `ℂ`-linear maps out of `((α →₀ ℂ) ⊗[ℂ] (β →₀ ℂ)) ⊗[ℂ] (γ →₀ ℂ)` on basis
tensors. -/
theorem finsupp_tensor3_linearMap_ext {α β γ M : Type*} [AddCommGroup M] [Module ℂ M]
    {f g : (((α →₀ ℂ) ⊗[ℂ] (β →₀ ℂ)) ⊗[ℂ] (γ →₀ ℂ)) →ₗ[ℂ] M}
    (h : ∀ a b c, f ((Finsupp.single a 1 ⊗ₜ[ℂ] Finsupp.single b 1) ⊗ₜ[ℂ] Finsupp.single c 1) =
      g ((Finsupp.single a 1 ⊗ₜ[ℂ] Finsupp.single b 1) ⊗ₜ[ℂ] Finsupp.single c 1)) : f = g := by
  apply TensorProduct.ext'
  intro t v₃
  induction t using TensorProduct.inductionOn with
  | tmul v₁ v₂ =>
    induction v₁ using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [TensorProduct.add_tmul, hx, hy]
    | single a c₁ =>
      induction v₂ using Finsupp.induction_linear with
      | zero => simp
      | add x y hx hy => simp [TensorProduct.tmul_add, TensorProduct.add_tmul, hx, hy]
      | single b c₂ =>
        induction v₃ using Finsupp.induction_linear with
        | zero => simp
        | add x y hx hy => simp [TensorProduct.tmul_add, hx, hy]
        | single c c₃ =>
          have h1 : Finsupp.single a c₁ = c₁ • Finsupp.single a 1 := by simp [Finsupp.smul_single]
          have h2 : Finsupp.single b c₂ = c₂ • Finsupp.single b 1 := by simp [Finsupp.smul_single]
          have h3 : Finsupp.single c c₃ = c₃ • Finsupp.single c 1 := by simp [Finsupp.smul_single]
          rw [h1, h2, h3]
          simp only [TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', map_smul, h a b c]
  | add x y hx hy => simp [TensorProduct.add_tmul, hx, hy]

/-- Extensionality for `ℂ`-linear maps out of `ℂ ⊗[ℂ] (α →₀ ℂ)`. -/
theorem finsupp_left_scalar_tensor_ext {α M : Type*} [AddCommGroup M] [Module ℂ M]
    {f g : (ℂ ⊗[ℂ] (α →₀ ℂ)) →ₗ[ℂ] M}
    (h : ∀ a, f ((1 : ℂ) ⊗ₜ[ℂ] Finsupp.single a 1) =
      g ((1 : ℂ) ⊗ₜ[ℂ] Finsupp.single a 1)) : f = g := by
  apply TensorProduct.ext'
  intro r v
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [TensorProduct.tmul_add, hx, hy]
  | single a c =>
    have hr : (r : ℂ) = r • (1 : ℂ) := by simp
    have hc : Finsupp.single a c = c • Finsupp.single a 1 := by simp [Finsupp.smul_single]
    rw [hr, hc, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul]
    simp only [map_smul]
    rw [h a]

/-- Extensionality for `ℂ`-linear maps out of `(α →₀ ℂ) ⊗[ℂ] ℂ`. -/
theorem finsupp_right_scalar_tensor_ext {α M : Type*} [AddCommGroup M] [Module ℂ M]
    {f g : ((α →₀ ℂ) ⊗[ℂ] ℂ) →ₗ[ℂ] M}
    (h : ∀ a, f (Finsupp.single a 1 ⊗ₜ[ℂ] (1 : ℂ)) =
      g (Finsupp.single a 1 ⊗ₜ[ℂ] (1 : ℂ))) : f = g := by
  apply TensorProduct.ext'
  intro v r
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [TensorProduct.add_tmul, hx, hy]
  | single a c =>
    have hr : (r : ℂ) = r • (1 : ℂ) := by simp
    have hc : Finsupp.single a c = c • Finsupp.single a 1 := by simp [Finsupp.smul_single]
    rw [hr, hc, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul]
    simp only [map_smul]
    rw [h a]

/-! ### Free Fock Space $\mathcal{F}$ (Section 3, Proposition 3.1) -/

/-- The $n$-particle sector $\mathcal{F}_n(\mathbb{C}^m) = \mathbb{C}([m]^n)$ of the free Fock
space on $m$ modes (`main.tex:376`). -/
abbrev FreeFockSector (m n : ℕ) : Type := (Fin n → Fin m) →₀ ℂ

/-- The full free Fock space $\mathcal{F}(\mathbb{C}^m) = \bigoplus_{n=0}^\infty
(\mathbb{C}^m)^{\otimes n} \cong \mathbb{C}([m]^*)$ of finite mode lists (`main.tex:370-374`). -/
abbrev FreeFock (m : ℕ) : Type := List (Fin m) →₀ ℂ

/-- Action of an $m \times k$ complex matrix $A$ on the $n$-particle free Fock sector:
$\mathcal{F}_n(A) = A^{\otimes n}$ (`main.tex:381`). In row-to-column diagrammatic convention,
$|X\rangle \mapsto \sum_{Y \in [k]^n} (\prod_{i=1}^n A_{X_i, Y_i}) |Y\rangle$. -/
noncomputable def freeFockSectorMap {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℂ) (n : ℕ) :
    FreeFockSector m n →ₗ[ℂ] FreeFockSector k n :=
  Finsupp.lsum ℂ fun X ↦
    LinearMap.toSpanSingleton ℂ _
      (∑ Y : Fin n → Fin k, (∏ i : Fin n, A (X i) (Y i)) • Finsupp.single Y 1)

theorem freeFockSectorMap_single {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℂ) (n : ℕ)
    (X : Fin n → Fin m) :
    freeFockSectorMap A n (Finsupp.single X 1) =
      ∑ Y : Fin n → Fin k, (∏ i : Fin n, A (X i) (Y i)) • Finsupp.single Y 1 := by
  simp [freeFockSectorMap]

theorem freeFockSectorMap_single_apply {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℂ) (n : ℕ)
    (X : Fin n → Fin m) (Y : Fin n → Fin k) :
    freeFockSectorMap A n (Finsupp.single X 1) Y = ∏ i : Fin n, A (X i) (Y i) := by
  rw [freeFockSectorMap_single, finsupp_sum_apply]
  rw [Finset.sum_eq_single Y]
  · simp
  · intro Z _ hZY
    simp [hZY]
  · intro h
    exact (h (Finset.mem_univ _)).elim

theorem freeFockSectorMap_one (m n : ℕ) :
    freeFockSectorMap (1 : Matrix (Fin m) (Fin m) ℂ) n = LinearMap.id := by
  ext X Y
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, freeFockSectorMap_single_apply,
    LinearMap.id_apply, Matrix.one_apply, Finsupp.single_apply]
  by_cases hXY : X = Y
  · subst hXY; simp
  · simp only [hXY, ↓reduceIte]
    have hex : ∃ i : Fin n, X i ≠ Y i := by
      by_contra h
      push Not at h
      exact hXY (funext h)
    rcases hex with ⟨i, hi⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

theorem freeFockSectorMap_mul {m k l : ℕ} (A : Matrix (Fin m) (Fin k) ℂ)
    (B : Matrix (Fin k) (Fin l) ℂ) (n : ℕ) :
    freeFockSectorMap (A * B) n = freeFockSectorMap B n ∘ₗ freeFockSectorMap A n := by
  ext X Z
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, freeFockSectorMap_single_apply]
  rw [freeFockSectorMap_single, map_sum, finsupp_sum_apply]
  simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, freeFockSectorMap_single_apply]
  calc
    ∏ i : Fin n, (A * B) (X i) (Z i)
        = ∏ i : Fin n, ∑ y : Fin k, A (X i) y * B y (Z i) := by
          simp [Matrix.mul_apply]
    _ = ∑ Y : Fin n → Fin k, ∏ i : Fin n, (A (X i) (Y i) * B (Y i) (Z i)) := by
          rw [Fintype.prod_sum]
    _ = ∑ Y : Fin n → Fin k, (∏ i : Fin n, A (X i) (Y i)) * (∏ i : Fin n, B (Y i) (Z i)) := by
          congr 1; ext Y; exact Finset.prod_mul_distrib

theorem freeFockSectorMap_reindexMatrix {m k : ℕ} (e : Fin m ≃ Fin k) (n : ℕ)
    (X : Fin n → Fin m) :
    freeFockSectorMap (reindexMatrix e) n (Finsupp.single X 1) =
      Finsupp.single (e ∘ X) 1 := by
  ext Y
  rw [freeFockSectorMap_single_apply, Finsupp.single_apply]
  by_cases hY : e ∘ X = Y
  · subst hY; simp [reindexMatrix_apply]
  · simp only [hY, ↓reduceIte]
    have hex : ∃ i : Fin n, e (X i) ≠ Y i := by
      by_contra h
      push Not at h
      exact hY (funext h)
    rcases hex with ⟨i, hi⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [reindexMatrix_apply, hi])

/-- Action of an $m \times k$ complex matrix $A$ on the full free Fock space
$\mathcal{F}(\mathbb{C}^m) = \mathbb{C}([m]^*)$, acting on each length-$n$ word sector by
$A^{\otimes n}$. -/
noncomputable def freeFockMap {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℂ) :
    FreeFock m →ₗ[ℂ] FreeFock k :=
  Finsupp.lsum ℂ fun l ↦
    LinearMap.toSpanSingleton ℂ _
      (∑ Y : Fin l.length → Fin k,
        (∏ i : Fin l.length, A (l.get i) (Y i)) • Finsupp.single (List.ofFn Y) 1)

theorem freeFockMap_single {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℂ) (l : List (Fin m)) :
    freeFockMap A (Finsupp.single l 1) =
      ∑ Y : Fin l.length → Fin k,
        (∏ i : Fin l.length, A (l.get i) (Y i)) • Finsupp.single (List.ofFn Y) 1 := by
  simp [freeFockMap]

theorem freeFockMap_single_apply {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℂ)
    (l : List (Fin m)) (r : List (Fin k)) :
    freeFockMap A (Finsupp.single l 1) r =
      if h : r.length = l.length then
        ∏ i : Fin l.length, A (l.get i) (r.get (i.cast h.symm))
      else 0 := by
  rw [freeFockMap_single, finsupp_sum_apply]
  split_ifs with hlen
  · let Y₀ : Fin l.length → Fin k := fun i ↦ r.get (i.cast hlen.symm)
    have hY₀ : List.ofFn Y₀ = r := by
      apply List.ext_get (by simp [hlen])
      intro n h₁ h₂
      simp [Y₀]
    rw [Finset.sum_eq_single Y₀]
    · rw [hY₀, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]
    · intro Y _ hY
      have hne : List.ofFn Y ≠ r := by
        intro heq
        apply hY
        funext i
        have := congrArg (fun u : List (Fin k) ↦ u[i.1]?) heq
        simp only [List.getElem?_ofFn, i.2, ↓reduceDIte] at this
        have hr : r[i.1]? = some (r.get (i.cast hlen.symm)) := by
          rw [List.getElem?_eq_getElem (by omega)]
          rfl
        rw [hr] at this
        exact Option.some.inj this
      simp [hne]
    · intro hmem
      exact (hmem (Finset.mem_univ _)).elim
  · refine Finset.sum_eq_zero fun Y _ ↦ ?_
    have hne : List.ofFn Y ≠ r := by
      intro heq
      exact hlen (by rw [← heq, List.length_ofFn])
    simp [hne]

theorem freeFockMap_one (m : ℕ) :
    freeFockMap (1 : Matrix (Fin m) (Fin m) ℂ) = LinearMap.id := by
  ext l r
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, freeFockMap_single_apply,
    LinearMap.id_apply, Finsupp.single_apply]
  by_cases hlr : l = r
  · subst hlr; simp [Matrix.one_apply]
  · simp only [hlr, ↓reduceIte]
    split_ifs with hlen
    · have hex : ∃ i : Fin l.length, l.get i ≠ r.get (i.cast hlen.symm) := by
        by_contra h
        push Not at h
        apply hlr
        apply List.ext_get hlen.symm
        intro n hn₁ _
        exact h ⟨n, hn₁⟩
      rcases hex with ⟨i, hi⟩
      exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.one_apply_ne hi)
    · rfl

theorem freeFockMap_mul {m k t : ℕ} (A : Matrix (Fin m) (Fin k) ℂ)
    (B : Matrix (Fin k) (Fin t) ℂ) :
    freeFockMap (A * B) = freeFockMap B ∘ₗ freeFockMap A := by
  ext l r
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
  rw [freeFockMap_single_apply, freeFockMap_single, map_sum, finsupp_sum_apply]
  simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, freeFockMap_single_apply,
    List.length_ofFn]
  split_ifs with hlen
  · simp only [List.get_ofFn]
    have hcalc : ∏ i : Fin l.length, (A * B) (l.get i) (r.get (i.cast hlen.symm)) =
        ∑ Y : Fin l.length → Fin k,
          (∏ i : Fin l.length, A (l.get i) (Y i)) *
            (∏ i : Fin l.length, B (Y i) (r.get (i.cast hlen.symm))) := by
      calc
        ∏ i : Fin l.length, (A * B) (l.get i) (r.get (i.cast hlen.symm))
            = ∏ i : Fin l.length, ∑ y : Fin k, A (l.get i) y * B y (r.get (i.cast hlen.symm)) := by
              simp [Matrix.mul_apply]
        _ = ∑ Y : Fin l.length → Fin k,
              ∏ i : Fin l.length, A (l.get i) (Y i) * B (Y i) (r.get (i.cast hlen.symm)) := by
              rw [Fintype.prod_sum]
        _ = ∑ Y : Fin l.length → Fin k,
              (∏ i : Fin l.length, A (l.get i) (Y i)) *
                (∏ i : Fin l.length, B (Y i) (r.get (i.cast hlen.symm))) := by
              congr 1; ext Y; exact Finset.prod_mul_distrib
    rw [hcalc]
    refine Finset.sum_congr rfl fun Y _ ↦ ?_
    congr 1
    rw [← Equiv.prod_comp (finCongr (List.length_ofFn (f := Y)).symm)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [finCongr_apply]
  · simp

theorem freeFockMap_reindexMatrix {m k : ℕ} (e : Fin m ≃ Fin k) (l : List (Fin m)) :
    freeFockMap (reindexMatrix e) (Finsupp.single l 1) = Finsupp.single (l.map e) 1 := by
  ext r
  rw [freeFockMap_single_apply, Finsupp.single_apply]
  by_cases hr : l.map e = r
  · subst hr; simp [reindexMatrix_apply]
  · simp only [hr, ↓reduceIte]
    split_ifs with hlen
    · have hex : ∃ i : Fin l.length, e (l.get i) ≠ r.get (i.cast hlen.symm) := by
        by_contra h
        push Not at h
        apply hr
        apply List.ext_get (by simp [hlen])
        intro n hn₁ _
        have hn' : n < l.length := by simpa using hn₁
        simpa using h ⟨n, hn'⟩
      rcases hex with ⟨i, hi⟩
      exact Finset.prod_eq_zero (Finset.mem_univ i)
        (by rw [reindexMatrix_apply]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hi)
    · rfl

/-- **Proposition 3.1 (functorial part, `main.tex:379-384`)**: The free Fock space functor
$\mathcal{F} : \mathbf{Mat}_\oplus \to \mathbf{Vect}_\otimes$ sending $m$ to
$\mathcal{F}(\mathbb{C}^m)$ and $A : m \to k$ to $\bigoplus_n A^{\otimes n}$. -/
@[expose] noncomputable def freeFockFunctor : MatPlus ⥤ ModuleCat.{0} ℂ where
  obj m := ModuleCat.of ℂ (FreeFock m.size)
  map f := ModuleCat.ofHom (freeFockMap f.toMatrix)
  map_id m := ModuleCat.hom_ext (by
    change freeFockMap (1 : Matrix (Fin m.size) (Fin m.size) ℂ) = LinearMap.id
    exact freeFockMap_one m.size)
  map_comp f g := ModuleCat.hom_ext (by
    change freeFockMap (f.toMatrix * g.toMatrix) =
      freeFockMap g.toMatrix ∘ₗ freeFockMap f.toMatrix
    exact freeFockMap_mul f.toMatrix g.toMatrix)

/-- Canonical concatenation map $\mathcal{F}(m_1) \otimes \mathcal{F}(m_2) \to
\mathcal{F}(m_1 + m_2)$ sending $|l_1\rangle \otimes |l_2\rangle$ to
$|l_1 \oplus l_2\rangle$ (concatenation after shifting mode indices), giving the lax monoidal
structure on `freeFockFunctor`. -/
noncomputable def freeFockConcat (m₁ m₂ : ℕ) :
    (FreeFock m₁ ⊗[ℂ] FreeFock m₂) →ₗ[ℂ] FreeFock (m₁ + m₂) :=
  (Finsupp.lsum ℂ fun p : List (Fin m₁) × List (Fin m₂) ↦
    LinearMap.toSpanSingleton ℂ _
      (Finsupp.single (p.1.map (Fin.castAdd m₂) ++ p.2.map (Fin.natAdd m₁)) 1)).comp
    (finsuppTensorFinsupp' ℂ (List (Fin m₁)) (List (Fin m₂))).toLinearMap

theorem freeFockConcat_tmul_single (m₁ m₂ : ℕ) (l₁ : List (Fin m₁)) (l₂ : List (Fin m₂)) :
    freeFockConcat m₁ m₂ (Finsupp.single l₁ 1 ⊗ₜ[ℂ] Finsupp.single l₂ 1) =
      Finsupp.single (l₁.map (Fin.castAdd m₂) ++ l₂.map (Fin.natAdd m₁)) 1 := by
  simp [freeFockConcat, finsuppTensorFinsupp'_single_tmul_single]

private lemma freeFockMap_blockDiag_concat {m₁ k₁ m₂ k₂ : ℕ}
    (A : Matrix (Fin m₁) (Fin k₁) ℂ) (B : Matrix (Fin m₂) (Fin k₂) ℂ)
    (l₁ : List (Fin m₁)) (l₂ : List (Fin m₂)) :
    freeFockMap (blockDiag A B)
        (Finsupp.single (l₁.map (Fin.castAdd m₂) ++ l₂.map (Fin.natAdd m₁)) 1) =
      freeFockConcat k₁ k₂
        (TensorProduct.map (freeFockMap A) (freeFockMap B)
          (Finsupp.single l₁ 1 ⊗ₜ[ℂ] Finsupp.single l₂ 1)) := by
  conv_rhs =>
    rw [TensorProduct.map_tmul, freeFockMap_single, freeFockMap_single, TensorProduct.sum_tmul,
      map_sum]
  simp only [TensorProduct.tmul_sum, map_sum, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul,
    map_smul, freeFockConcat_tmul_single, smul_smul]
  ext r
  rw [freeFockMap_single_apply, finsupp_sum_apply]
  simp only [finsupp_sum_apply, Finsupp.smul_apply, smul_eq_mul]
  split_ifs with hlen'
  · have hlen : r.length = l₁.length + l₂.length := by simpa using hlen'
    by_cases hsplit : (∀ i : Fin l₁.length, (r.get ⟨i.1, by omega⟩).1 < k₁) ∧
        (∀ j : Fin l₂.length, k₁ ≤ (r.get ⟨l₁.length + j.1, by omega⟩).1)
    · rcases hsplit with ⟨h1, h2⟩
      let Y₁ : Fin l₁.length → Fin k₁ := fun i ↦ ⟨(r.get ⟨i.1, by omega⟩).1, h1 i⟩
      let Y₂ : Fin l₂.length → Fin k₂ := fun j ↦
        ⟨(r.get ⟨l₁.length + j.1, by omega⟩).1 - k₁, by
          have := (r.get ⟨l₁.length + j.1, by omega⟩).2
          have := h2 j
          omega⟩
      have hconcat : (List.ofFn Y₁).map (Fin.castAdd k₂) ++
          (List.ofFn Y₂).map (Fin.natAdd k₁) = r := by
        apply List.ext_getElem (by simp [hlen])
        intro n hn₁ hn₂
        by_cases hnl : n < l₁.length
        · rw [List.getElem_append_left (by simp [hnl])]
          apply Fin.ext
          simp [Y₁]
        · rw [List.getElem_append_right (by simp; omega)]
          have hge : l₁.length ≤ n := Nat.le_of_not_lt hnl
          have hsub : n - l₁.length < l₂.length := by omega
          apply Fin.ext
          have h2n := h2 ⟨n - l₁.length, hsub⟩
          have heqidx : l₁.length + (n - l₁.length) = n := Nat.add_sub_of_le hge
          simp only [List.getElem_map, List.getElem_ofFn, Fin.val_natAdd, Y₂, List.length_map,
            List.length_ofFn, List.get_eq_getElem]
          have h2n' : k₁ ≤ r[n].val := by simpa [heqidx] using h2n
          have hget : r[l₁.length + (n - l₁.length)] = r[n] := by simp [heqidx]
          rw [hget]
          omega
      have huniq : ∀ (Z₁ : Fin l₁.length → Fin k₁) (Z₂ : Fin l₂.length → Fin k₂),
          (List.ofFn Z₁).map (Fin.castAdd k₂) ++ (List.ofFn Z₂).map (Fin.natAdd k₁) = r →
            Z₁ = Y₁ ∧ Z₂ = Y₂ := by
        intro Z₁ Z₂ heq
        constructor
        · funext i
          have hget := congrArg (fun u : List (Fin (k₁ + k₂)) ↦ u[i.1]?) heq
          rw [List.getElem?_append_left (by simp)] at hget
          rw [List.getElem?_eq_getElem (by simp), List.getElem?_eq_getElem (by omega)] at hget
          have hval := congrArg Fin.val (Option.some.inj hget)
          apply Fin.ext
          simpa [Y₁] using hval
        · funext j
          have hget := congrArg (fun u : List (Fin (k₁ + k₂)) ↦ u[l₁.length + j.1]?) heq
          rw [List.getElem?_append_right (by simp)] at hget
          rw [List.getElem?_eq_getElem (by simp), List.getElem?_eq_getElem (by omega)] at hget
          have hval := congrArg Fin.val (Option.some.inj hget)
          apply Fin.ext
          simp only [List.length_map, List.length_ofFn, Nat.add_sub_cancel_left,
            List.getElem_map, List.getElem_ofFn, Fin.eta, Fin.val_natAdd, Y₂,
            List.get_eq_getElem] at hval ⊢
          omega
      rw [Finset.sum_eq_single Y₁]
      · rw [Finset.sum_eq_single Y₂]
        · simp only [hconcat, Finsupp.single_eq_same, mul_one]
          let eLen : Fin (l₁.length + l₂.length) ≃
              Fin (l₁.map (Fin.castAdd m₂) ++ l₂.map (Fin.natAdd m₁)).length :=
            finCongr (by simp)
          rw [← Equiv.prod_comp eLen, Fin.prod_univ_add, mul_comm]
          congr 1
          · refine Finset.prod_congr rfl fun j _ ↦ ?_
            have hgetL : (l₁.map (Fin.castAdd m₂) ++ l₂.map (Fin.natAdd m₁)).get
                (eLen (Fin.natAdd l₁.length j)) = Fin.natAdd m₁ (l₂.get j) := by
              simp only [List.get_eq_getElem, eLen, finCongr_apply, Fin.val_cast,
                Fin.val_natAdd]
              rw [List.getElem_append_right (by simp)]
              simp
            have hgetR : r.get ((eLen (Fin.natAdd l₁.length j)).cast hlen'.symm) =
                Fin.natAdd k₁ (Y₂ j) := by
              apply Fin.ext
              have h2j : k₁ ≤ r[l₁.length + j.1].1 := h2 j
              simp only [eLen, finCongr_apply, Fin.val_cast, Fin.val_natAdd, Y₂,
                List.get_eq_getElem]
              omega
            rw [hgetL, hgetR, blockDiag_natAdd_natAdd]
          · refine Finset.prod_congr rfl fun i _ ↦ ?_
            have hgetL : (l₁.map (Fin.castAdd m₂) ++ l₂.map (Fin.natAdd m₁)).get
                (eLen (Fin.castAdd l₂.length i)) = Fin.castAdd m₂ (l₁.get i) := by
              simp only [List.get_eq_getElem, eLen, finCongr_apply, Fin.val_cast,
                Fin.val_castAdd]
              rw [List.getElem_append_left (by simp)]
              simp
            have hgetR : r.get ((eLen (Fin.castAdd l₂.length i)).cast hlen'.symm) =
                Fin.castAdd k₂ (Y₁ i) := by
              apply Fin.ext
              simp [eLen, Y₁]
            rw [hgetL, hgetR, blockDiag_castAdd_castAdd]
        · intro Z₂ _ hZ₂
          have hne : (List.ofFn Y₁).map (Fin.castAdd k₂) ++
              (List.ofFn Z₂).map (Fin.natAdd k₁) ≠ r :=
            fun heq ↦ hZ₂ (huniq Y₁ Z₂ heq).2
          simp only [Finsupp.single_apply, hne, ↓reduceIte, mul_zero]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro Z₁ _ hZ₁
        refine Finset.sum_eq_zero fun Z₂ _ ↦ ?_
        have hne : (List.ofFn Z₁).map (Fin.castAdd k₂) ++
            (List.ofFn Z₂).map (Fin.natAdd k₁) ≠ r :=
          fun heq ↦ hZ₁ (huniq Z₁ Z₂ heq).1
        simp only [Finsupp.single_apply, hne, ↓reduceIte, mul_zero]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · have hRHS : ∑ x : Fin l₁.length → Fin k₁, ∑ x_1 : Fin l₂.length → Fin k₂,
          (∏ i : Fin l₂.length, B (l₂.get i) (x_1 i)) *
            (∏ i : Fin l₁.length, A (l₁.get i) (x i)) *
            Finsupp.single
              (List.map (Fin.castAdd k₂) (List.ofFn x) ++
                List.map (Fin.natAdd k₁) (List.ofFn x_1)) 1 r = 0 := by
        refine Finset.sum_eq_zero fun Z₁ _ ↦ Finset.sum_eq_zero fun Z₂ _ ↦ ?_
        have hne : List.map (Fin.castAdd k₂) (List.ofFn Z₁) ++
            List.map (Fin.natAdd k₁) (List.ofFn Z₂) ≠ r := by
          intro heq
          apply hsplit
          constructor
          · intro i
            have hget := congrArg (fun u : List (Fin (k₁ + k₂)) ↦ u[i.1]?) heq
            rw [List.getElem?_append_left (by simp), List.getElem?_eq_getElem (by simp),
              List.getElem?_eq_getElem (by omega)] at hget
            have hval := congrArg Fin.val (Option.some.inj hget)
            simp only [List.getElem_map, List.getElem_ofFn, Fin.val_castAdd,
              List.get_eq_getElem] at hval ⊢
            rw [← hval]
            exact (Z₁ i).2
          · intro j
            have hget := congrArg (fun u : List (Fin (k₁ + k₂)) ↦ u[l₁.length + j.1]?) heq
            rw [List.getElem?_append_right (by simp), List.getElem?_eq_getElem (by simp),
              List.getElem?_eq_getElem (by omega)] at hget
            have hval := congrArg Fin.val (Option.some.inj hget)
            simp only [List.length_map, List.length_ofFn, Nat.add_sub_cancel_left,
              List.getElem_map, List.getElem_ofFn, Fin.val_natAdd,
              List.get_eq_getElem] at hval ⊢
            rw [← hval]
            exact Nat.le_add_right _ _
        simp only [Finsupp.single_apply, hne, ↓reduceIte, mul_zero]
      rw [hRHS]
      rw [not_and_or] at hsplit
      rcases hsplit with h1 | h2
      · push Not at h1
        rcases h1 with ⟨i, hi⟩
        let idx : Fin (l₁.map (Fin.castAdd m₂) ++ l₂.map (Fin.natAdd m₁)).length :=
          ⟨i.1, by simp; omega⟩
        refine Finset.prod_eq_zero (Finset.mem_univ idx) ?_
        have hgetL : (l₁.map (Fin.castAdd m₂) ++ l₂.map (Fin.natAdd m₁)).get idx =
            Fin.castAdd m₂ (l₁.get i) := by
          simp only [List.get_eq_getElem, idx]
          rw [List.getElem_append_left (by simp)]
          simp
        let j₂ : Fin k₂ := ⟨(r.get (idx.cast hlen'.symm)).1 - k₁, by
          have := (r.get (idx.cast hlen'.symm)).2
          have hi' : k₁ ≤ (r.get (idx.cast hlen'.symm)).1 := by simpa [idx] using hi
          omega⟩
        have hgetR : r.get (idx.cast hlen'.symm) = Fin.natAdd k₁ j₂ := by
          apply Fin.ext
          have hi' : k₁ ≤ (r.get (idx.cast hlen'.symm)).1 := by simpa [idx] using hi
          simp only [Fin.val_natAdd, j₂]
          omega
        rw [hgetL, hgetR, blockDiag_castAdd_natAdd]
      · push Not at h2
        rcases h2 with ⟨j, hj⟩
        let idx : Fin (l₁.map (Fin.castAdd m₂) ++ l₂.map (Fin.natAdd m₁)).length :=
          ⟨l₁.length + j.1, by simp⟩
        refine Finset.prod_eq_zero (Finset.mem_univ idx) ?_
        have hgetL : (l₁.map (Fin.castAdd m₂) ++ l₂.map (Fin.natAdd m₁)).get idx =
            Fin.natAdd m₁ (l₂.get j) := by
          simp only [List.get_eq_getElem, idx]
          rw [List.getElem_append_right (by simp)]
          simp
        let j₁ : Fin k₁ := ⟨(r.get (idx.cast hlen'.symm)).1, by simpa [idx] using hj⟩
        have hgetR : r.get (idx.cast hlen'.symm) = Fin.castAdd k₂ j₁ := by
          apply Fin.ext
          simp [j₁]
        rw [hgetL, hgetR, blockDiag_natAdd_castAdd]
  · symm
    refine Finset.sum_eq_zero fun Z₁ _ ↦ Finset.sum_eq_zero fun Z₂ _ ↦ ?_
    have hne : List.map (Fin.castAdd k₂) (List.ofFn Z₁) ++
        List.map (Fin.natAdd k₁) (List.ofFn Z₂) ≠ r := by
      intro heq
      exact hlen' (by rw [← heq]; simp)
    simp only [Finsupp.single_apply, hne, ↓reduceIte, mul_zero]

/-- **Proposition 3.1 (repaired lax monoidal structure)**: The free Fock space functor
`freeFockFunctor` is lax monoidal via concatenation of mode lists. -/
noncomputable instance instLaxMonoidalFreeFockFunctor : freeFockFunctor.LaxMonoidal where
  ε := ModuleCat.ofHom (X := 𝟙_ (ModuleCat.{0} ℂ)) (Y := freeFockFunctor.obj (𝟙_ MatPlus))
    (LinearMap.toSpanSingleton ℂ (FreeFock 0) (Finsupp.single [] 1))
  μ m₁ m₂ := ModuleCat.ofHom
    (X := freeFockFunctor.obj m₁ ⊗ freeFockFunctor.obj m₂)
    (Y := freeFockFunctor.obj (m₁ ⊗ m₂))
    (freeFockConcat m₁.size m₂.size)
  μ_natural_left f m₂ := by
    apply ModuleCat.hom_ext
    refine finsupp_tensor_linearMap_ext fun l₁ l₂ ↦ ?_
    change freeFockConcat _ m₂.size (freeFockMap f.toMatrix (Finsupp.single l₁ 1) ⊗ₜ[ℂ]
        Finsupp.single l₂ 1) =
      freeFockMap (blockDiag f.toMatrix 1)
        (freeFockConcat _ m₂.size (Finsupp.single l₁ 1 ⊗ₜ[ℂ] Finsupp.single l₂ 1))
    rw [freeFockConcat_tmul_single]
    have h := freeFockMap_blockDiag_concat f.toMatrix (1 : Matrix (Fin m₂.size) (Fin m₂.size) ℂ)
      l₁ l₂
    rw [freeFockMap_one] at h
    exact h.symm
  μ_natural_right m₁ g := by
    apply ModuleCat.hom_ext
    refine finsupp_tensor_linearMap_ext fun l₁ l₂ ↦ ?_
    change freeFockConcat m₁.size _ (Finsupp.single l₁ 1 ⊗ₜ[ℂ]
        freeFockMap g.toMatrix (Finsupp.single l₂ 1)) =
      freeFockMap (blockDiag 1 g.toMatrix)
        (freeFockConcat m₁.size _ (Finsupp.single l₁ 1 ⊗ₜ[ℂ] Finsupp.single l₂ 1))
    rw [freeFockConcat_tmul_single]
    have h := freeFockMap_blockDiag_concat (1 : Matrix (Fin m₁.size) (Fin m₁.size) ℂ) g.toMatrix
      l₁ l₂
    rw [freeFockMap_one] at h
    exact h.symm
  associativity m₁ m₂ m₃ := by
    apply ModuleCat.hom_ext
    refine finsupp_tensor3_linearMap_ext fun l₁ l₂ l₃ ↦ ?_
    change freeFockMap (reindexMatrix (finAddAssocEquiv m₁.size m₂.size m₃.size))
        (freeFockConcat (m₁.size + m₂.size) m₃.size
          (freeFockConcat m₁.size m₂.size
            (Finsupp.single l₁ 1 ⊗ₜ[ℂ] Finsupp.single l₂ 1) ⊗ₜ[ℂ] Finsupp.single l₃ 1)) =
      freeFockConcat m₁.size (m₂.size + m₃.size)
        (Finsupp.single l₁ 1 ⊗ₜ[ℂ]
          freeFockConcat m₂.size m₃.size
            (Finsupp.single l₂ 1 ⊗ₜ[ℂ] Finsupp.single l₃ 1))
    rw [freeFockConcat_tmul_single, freeFockConcat_tmul_single,
      freeFockConcat_tmul_single, freeFockConcat_tmul_single,
      freeFockMap_reindexMatrix]
    congr 1
    simp only [List.map_append, List.map_map, List.append_assoc]
    congr 1
    · refine List.map_congr_left fun x _ ↦ ?_
      apply Fin.ext; simp
    · congr 1
      · refine List.map_congr_left fun y _ ↦ ?_
        apply Fin.ext; simp
      · refine List.map_congr_left fun z _ ↦ ?_
        apply Fin.ext; simp; omega
  left_unitality m := by
    apply ModuleCat.hom_ext
    refine finsupp_left_scalar_tensor_ext fun l ↦ ?_
    change (1 : ℂ) • Finsupp.single l 1 =
      freeFockMap (reindexMatrix (finZeroAddEquiv m.size))
        (freeFockConcat 0 m.size (((1 : ℂ) • Finsupp.single [] 1) ⊗ₜ[ℂ] Finsupp.single l 1))
    simp only [one_smul, freeFockConcat_tmul_single, freeFockMap_reindexMatrix, List.map_nil,
      List.nil_append, List.map_map]
    congr 1
    symm
    convert List.map_id l using 2
    funext x
    apply Fin.ext
    simp [finZeroAddEquiv_val]
  right_unitality m := by
    apply ModuleCat.hom_ext
    refine finsupp_right_scalar_tensor_ext fun l ↦ ?_
    change (1 : ℂ) • Finsupp.single l 1 =
      freeFockMap (1 : Matrix (Fin (m.size + 0)) (Fin m.size) ℂ)
        (freeFockConcat m.size 0 (Finsupp.single l 1 ⊗ₜ[ℂ] ((1 : ℂ) • Finsupp.single [] 1)))
    simp only [one_smul, freeFockConcat_tmul_single, List.map_nil, List.append_nil]
    have hmap : l.map (Fin.castAdd 0) = l := by
      convert List.map_id l using 2
      funext x
      exact Fin.ext rfl
    rw [hmap]
    have hone : freeFockMap (1 : Matrix (Fin (m.size + 0)) (Fin m.size) ℂ)
        (Finsupp.single l 1) = Finsupp.single l 1 := by
      simpa using LinearMap.congr_fun (freeFockMap_one m.size) (Finsupp.single l 1)
    rw [hone]

/-- Disproof witness (`main.tex:383`): the concatenation lax monoidal map
$\mu_{1,1} : \mathcal{F}(\mathbb{C}) \otimes \mathcal{F}(\mathbb{C}) \to \mathcal{F}(\mathbb{C}^2)$
is not surjective, because the word $[1, 0]$ does not lie in its range. -/
theorem freeFock_laxMonoidal_μ_not_surjective :
    ¬ Function.Surjective (Functor.LaxMonoidal.μ freeFockFunctor ⟨1⟩ ⟨1⟩).hom := by
  intro hsurj
  let w : List (Fin 2) := [⟨1, by omega⟩, ⟨0, by omega⟩]
  rcases hsurj (Finsupp.single w (1 : ℂ)) with ⟨t, ht⟩
  have hzero : ∀ t' : FreeFock 1 ⊗[ℂ] FreeFock 1, freeFockConcat 1 1 t' w = 0 := by
    intro t'
    induction t' using TensorProduct.inductionOn with
    | tmul v₁ v₂ =>
      induction v₁ using Finsupp.induction_linear with
      | zero => simp
      | add a b ha hb =>
        simp only [TensorProduct.add_tmul, map_add, Finsupp.add_apply, ha, hb, add_zero]
      | single l₁ c₁ =>
        induction v₂ using Finsupp.induction_linear with
        | zero => simp
        | add a b ha hb =>
          simp only [TensorProduct.tmul_add, map_add, Finsupp.add_apply, ha, hb, add_zero]
        | single l₂ c₂ =>
          have h1 : Finsupp.single l₁ c₁ = c₁ • Finsupp.single l₁ 1 := by simp [Finsupp.smul_single]
          have h2 : Finsupp.single l₂ c₂ = c₂ • Finsupp.single l₂ 1 := by simp [Finsupp.smul_single]
          rw [h1, h2, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, map_smul, map_smul,
            freeFockConcat_tmul_single, Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul,
            smul_eq_mul]
          have hne : l₁.map (Fin.castAdd 1) ++ l₂.map (Fin.natAdd 1) ≠ w := by
            intro heq
            have hlen : l₁.length + l₂.length = 2 := by
              simpa [w] using congrArg List.length heq
            cases l₁ with
            | nil =>
              cases l₂ with
              | nil => simp at hlen
              | cons a l₂' =>
                cases l₂' with
                | nil => simp at hlen
                | cons b l₂'' =>
                  have := congrArg (fun u : List (Fin 2) ↦ u[1]?) heq
                  simp [w, Fin.natAdd] at this
            | cons a l₁' =>
              have := congrArg (fun u : List (Fin 2) ↦ u[0]?) heq
              simp [w, Fin.castAdd, Fin.eq_zero a] at this
          simp [hne]
    | add a b ha hb =>
      simp only [map_add, Finsupp.add_apply, ha, hb, add_zero]
  have h0 : freeFockConcat 1 1 t w = 0 := hzero t
  have ht' : freeFockConcat 1 1 t = Finsupp.single w (1 : ℂ) := by
    dsimp only [Functor.LaxMonoidal.μ, instLaxMonoidalFreeFockFunctor] at ht
    exact ht
  rw [ht', Finsupp.single_eq_same] at h0
  exact one_ne_zero h0

private lemma freeFockMap_scalar_one (a : ℂ) (l : List (Fin 1)) :
    freeFockMap (Matrix.of fun (_ _ : Fin 1) ↦ a) (Finsupp.single l 1) =
      a ^ l.length • Finsupp.single l 1 := by
  ext r
  rw [freeFockMap_single_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply]
  by_cases hlr : l = r
  · subst hlr; simp
  · simp only [hlr, ↓reduceIte, mul_zero]
    split_ifs with hlen
    · exfalso
      apply hlr
      apply List.ext_get hlen.symm
      intro n _ _
      exact Subsingleton.elim _ _
    · rfl

private lemma freeFockMap_blockDiag_scalar (a b : ℂ) (l : List (Fin 2)) :
    freeFockMap (blockDiag (Matrix.of fun (_ _ : Fin 1) ↦ a) (Matrix.of fun (_ _ : Fin 1) ↦ b))
        (Finsupp.single l 1) =
      (∏ i : Fin l.length, if (l.get i).1 = 0 then a else b) • Finsupp.single l 1 := by
  ext r
  rw [freeFockMap_single_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply]
  by_cases hlr : l = r
  · subst hlr
    simp only [↓reduceDIte, ↓reduceIte, mul_one]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hlt : (l.get i).1 < 2 := (l.get i).2
    by_cases h0 : (l.get i).1 = 0
    · have hcast : l.get i = Fin.castAdd 1 (0 : Fin 1) := Fin.ext (by
        change (l.get i).1 = 0; exact h0)
      change blockDiag (Matrix.of fun (_ _ : Fin 1) ↦ a) (Matrix.of fun (_ _ : Fin 1) ↦ b)
        (l.get i) (l.get i) = _
      rw [hcast, blockDiag_castAdd_castAdd]; simp
    · have hnat : l.get i = Fin.natAdd 1 (0 : Fin 1) := Fin.ext (by
        change (l.get i).1 = 1 + 0; omega)
      change blockDiag (Matrix.of fun (_ _ : Fin 1) ↦ a) (Matrix.of fun (_ _ : Fin 1) ↦ b)
        (l.get i) (l.get i) = _
      rw [hnat, blockDiag_natAdd_natAdd]; simp
  · simp only [hlr, ↓reduceIte, mul_zero]
    split_ifs with hlen
    · have hex : ∃ i : Fin l.length, l.get i ≠ r.get (i.cast hlen.symm) := by
        by_contra h
        push Not at h
        apply hlr
        apply List.ext_get hlen.symm
        intro n hn₁ _
        exact h ⟨n, hn₁⟩
      rcases hex with ⟨i, hi⟩
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      have hli : (l.get i).1 < 2 := (l.get i).2
      have hri : (r.get (i.cast hlen.symm)).1 < 2 := (r.get (i.cast hlen.symm)).2
      have hne : (l.get i).1 ≠ (r.get (i.cast hlen.symm)).1 := fun hv ↦ hi (Fin.ext hv)
      by_cases h0 : (l.get i).1 = 0
      · have hcast : l.get i = Fin.castAdd 1 (0 : Fin 1) := Fin.ext (by
          change (l.get i).1 = 0; exact h0)
        have hnat : r.get (i.cast hlen.symm) = Fin.natAdd 1 (0 : Fin 1) := Fin.ext (by
          change (r.get (i.cast hlen.symm)).1 = 1 + 0; omega)
        rw [hcast, hnat, blockDiag_castAdd_natAdd]
      · have hnat : l.get i = Fin.natAdd 1 (0 : Fin 1) := Fin.ext (by
          change (l.get i).1 = 1 + 0; omega)
        have hcast : r.get (i.cast hlen.symm) = Fin.castAdd 1 (0 : Fin 1) := Fin.ext (by
          change (r.get (i.cast hlen.symm)).1 = 0; omega)
        rw [hnat, hcast, blockDiag_natAdd_castAdd]
    · rfl

/-- **Disproof of strong monoidality in Proposition 3.1 (`main.tex:383`)**: The free Fock space
functor $\mathcal{F} : \mathbf{Mat}_\oplus \to \mathbf{Vect}_\otimes$ admits **no** strong
monoidal structure (`Functor.Monoidal`). Indeed, any natural isomorphism
$\mathcal{F}(1) \otimes \mathcal{F}(1) \cong \mathcal{F}(2)$ must preserve the joint
$(a \cdot b)$-eigenspace of $\mathrm{diag}(a, b)$, which is 1-dimensional in
$\mathcal{F}(1) \otimes \mathcal{F}(1)$ (spanned by $|[0]\rangle \otimes |[0]\rangle$) but at
least 2-dimensional in $\mathcal{F}(2)$ (containing the linearly independent vectors
$|[0, 1]\rangle$ and $|[1, 0]\rangle$). -/
theorem not_nonempty_freeFock_monoidal : ¬ Nonempty freeFockFunctor.Monoidal := by
  rintro ⟨hM⟩
  let iso : freeFockFunctor.obj ⟨1⟩ ⊗ freeFockFunctor.obj ⟨1⟩ ≅
      freeFockFunctor.obj (⟨1⟩ ⊗ ⟨1⟩) :=
    Functor.Monoidal.μIso freeFockFunctor ⟨1⟩ ⟨1⟩
  let e : FreeFock 2 ≃ₗ[ℂ] (FreeFock 1 ⊗[ℂ] FreeFock 1) :=
    { toFun := iso.inv.hom
      invFun := iso.hom.hom
      map_add' := iso.inv.hom.map_add
      map_smul' := iso.inv.hom.map_smul
      left_inv := fun w ↦ LinearMap.congr_fun (congrArg ModuleCat.Hom.hom iso.inv_hom_id) w
      right_inv := fun v ↦ LinearMap.congr_fun (congrArg ModuleCat.Hom.hom iso.hom_inv_id) v }
  have hnat : ∀ (a b : ℂ) (w : FreeFock 2),
      TensorProduct.map (freeFockMap (Matrix.of fun (_ _ : Fin 1) ↦ a))
          (freeFockMap (Matrix.of fun (_ _ : Fin 1) ↦ b)) (e w) =
        e (freeFockMap
          (blockDiag (Matrix.of fun (_ _ : Fin 1) ↦ a) (Matrix.of fun (_ _ : Fin 1) ↦ b)) w) := by
    intro a b w
    let f : (⟨1⟩ : MatPlus) ⟶ ⟨1⟩ := MatPlusHom.mk (Matrix.of fun _ _ ↦ a)
    let g : (⟨1⟩ : MatPlus) ⟶ ⟨1⟩ := MatPlusHom.mk (Matrix.of fun _ _ ↦ b)
    have hμ : (freeFockFunctor.map f ⊗ₘ freeFockFunctor.map g) ≫ iso.hom =
        iso.hom ≫ freeFockFunctor.map (f ⊗ₘ g) := by
      simp [iso]
    have hinv : iso.inv ≫ (freeFockFunctor.map f ⊗ₘ freeFockFunctor.map g) =
        freeFockFunctor.map (f ⊗ₘ g) ≫ iso.inv := by
      calc
        iso.inv ≫ (freeFockFunctor.map f ⊗ₘ freeFockFunctor.map g)
            = iso.inv ≫ (freeFockFunctor.map f ⊗ₘ freeFockFunctor.map g) ≫ iso.hom ≫ iso.inv := by
              simp
        _ = iso.inv ≫ ((freeFockFunctor.map f ⊗ₘ freeFockFunctor.map g) ≫ iso.hom) ≫ iso.inv := by
              simp [Category.assoc]
        _ = iso.inv ≫ (iso.hom ≫ freeFockFunctor.map (f ⊗ₘ g)) ≫ iso.inv := by rw [hμ]
        _ = freeFockFunctor.map (f ⊗ₘ g) ≫ iso.inv := by simp [Category.assoc]
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hinv) w
  let Φ : (FreeFock 1 ⊗[ℂ] FreeFock 1) ≃ₗ[ℂ] (List (Fin 1) × List (Fin 1) →₀ ℂ) :=
    finsuppTensorFinsupp' ℂ (List (Fin 1)) (List (Fin 1))
  have hΦ_diag : ∀ (a b : ℂ) (v : FreeFock 1 ⊗[ℂ] FreeFock 1)
      (p : List (Fin 1) × List (Fin 1)),
      Φ (TensorProduct.map (freeFockMap (Matrix.of fun (_ _ : Fin 1) ↦ a))
          (freeFockMap (Matrix.of fun (_ _ : Fin 1) ↦ b)) v) p =
        (a ^ p.1.length * b ^ p.2.length) * Φ v p := by
    intro a b v p
    induction v using TensorProduct.inductionOn with
    | tmul v₁ v₂ =>
      induction v₁ using Finsupp.induction_linear with
      | zero => simp
      | add x y hx hy =>
        simp only [TensorProduct.add_tmul, map_add, Finsupp.add_apply, mul_add] at hx hy ⊢
        rw [hx, hy]
      | single l₁ c₁ =>
        induction v₂ using Finsupp.induction_linear with
        | zero => simp
        | add x y hx hy =>
          simp only [TensorProduct.tmul_add, map_add, Finsupp.add_apply, mul_add] at hx hy ⊢
          rw [hx, hy]
        | single l₂ c₂ =>
          have h1 : Finsupp.single l₁ c₁ = c₁ • Finsupp.single l₁ 1 := by simp [Finsupp.smul_single]
          have h2 : Finsupp.single l₂ c₂ = c₂ • Finsupp.single l₂ 1 := by simp [Finsupp.smul_single]
          rw [h1, h2, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul]
          simp only [map_smul, TensorProduct.map_tmul, freeFockMap_scalar_one, Φ,
            finsuppTensorFinsupp'_single_tmul_single, Finsupp.smul_apply, smul_eq_mul,
            Finsupp.single_apply]
          by_cases hp : (l₁, l₂) = p
          · subst hp; simp; ring
          · simp [hp]
    | add x y hx hy =>
      simp only [map_add, Finsupp.add_apply, mul_add] at hx hy ⊢
      rw [hx, hy]
  have h1dim : ∀ (w : FreeFock 2),
      (∀ a b : ℂ, freeFockMap
        (blockDiag (Matrix.of fun (_ _ : Fin 1) ↦ a) (Matrix.of fun (_ _ : Fin 1) ↦ b)) w =
        (a * b) • w) →
      ∃ c : ℂ, e w = c • (Finsupp.single [(0 : Fin 1)] 1 ⊗ₜ[ℂ] Finsupp.single [0] 1) := by
    intro w hw
    refine ⟨Φ (e w) ([(0 : Fin 1)], [0]), ?_⟩
    apply Φ.injective
    ext p
    simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, Φ,
      finsuppTensorFinsupp'_single_tmul_single, Finsupp.single_apply]
    by_cases hp : ([(0 : Fin 1)], [(0 : Fin 1)]) = p
    · subst hp; simp
    · simp only [hp, ↓reduceIte, mul_zero]
      have heig : ∀ a b : ℂ,
          (a ^ p.1.length * b ^ p.2.length) * Φ (e w) p = (a * b) * Φ (e w) p := by
        intro a b
        have h1 := congrArg (fun t ↦ Φ t p) (hnat a b w)
        rw [hΦ_diag, hw a b, map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul] at h1
        exact h1
      by_cases hlen1 : p.1.length = 1
      · by_cases hlen2 : p.2.length = 1
        · exfalso
          apply hp
          ext1
          · apply List.ext_get (by simp [hlen1])
            intro n _ _; exact Subsingleton.elim _ _
          · apply List.ext_get (by simp [hlen2])
            intro n _ _; exact Subsingleton.elim _ _
        · have h2 := heig 1 2
          simp only [one_pow, one_mul] at h2
          have hne : (2 : ℂ) ^ p.2.length ≠ 2 := by
            intro heq
            have hnat2 : (2 : ℕ) ^ p.2.length = (2 : ℕ) ^ 1 := by
              exact_mod_cast (show ((2 : ℕ) ^ p.2.length : ℂ) = ((2 : ℕ) ^ 1 : ℂ) by
                simpa using heq)
            exact hlen2 (Nat.pow_right_injective (by omega) hnat2)
          have hsub : ((2 : ℂ) ^ p.2.length - 2) * Φ (e w) p = 0 := by linear_combination h2
          exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)
      · have h2 := heig 2 1
        simp only [one_pow, mul_one] at h2
        have hne : (2 : ℂ) ^ p.1.length ≠ 2 := by
          intro heq
          have hnat2 : (2 : ℕ) ^ p.1.length = (2 : ℕ) ^ 1 := by
            exact_mod_cast (show ((2 : ℕ) ^ p.1.length : ℂ) = ((2 : ℕ) ^ 1 : ℂ) by
              simpa using heq)
          exact hlen1 (Nat.pow_right_injective (by omega) hnat2)
        have hsub : ((2 : ℂ) ^ p.1.length - 2) * Φ (e w) p = 0 := by linear_combination h2
        exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)
  let w₁ : FreeFock 2 := Finsupp.single [⟨0, by omega⟩, ⟨1, by omega⟩] 1
  let w₂ : FreeFock 2 := Finsupp.single [⟨1, by omega⟩, ⟨0, by omega⟩] 1
  have hw₁ : ∀ a b : ℂ, freeFockMap
      (blockDiag (Matrix.of fun (_ _ : Fin 1) ↦ a) (Matrix.of fun (_ _ : Fin 1) ↦ b)) w₁ =
      (a * b) • w₁ := by
    intro a b
    dsimp only [w₁]
    rw [freeFockMap_blockDiag_scalar]
    congr 1
    simp [Fin.prod_univ_two]
  have hw₂ : ∀ a b : ℂ, freeFockMap
      (blockDiag (Matrix.of fun (_ _ : Fin 1) ↦ a) (Matrix.of fun (_ _ : Fin 1) ↦ b)) w₂ =
      (a * b) • w₂ := by
    intro a b
    dsimp only [w₂]
    rw [freeFockMap_blockDiag_scalar]
    congr 1
    simp [Fin.prod_univ_two, mul_comm]
  rcases h1dim w₁ hw₁ with ⟨c₁, hc₁⟩
  rcases h1dim w₂ hw₂ with ⟨c₂, hc₂⟩
  have hlin : e (c₂ • w₁ - c₁ • w₂) = 0 := by
    rw [map_sub, map_smul, map_smul, hc₁, hc₂, smul_smul, smul_smul, mul_comm c₂ c₁, sub_self]
  have hzero : c₂ • w₁ - c₁ • w₂ = 0 := e.injective (by rw [hlin, map_zero])
  have hne : ([⟨0, by omega⟩, ⟨1, by omega⟩] : List (Fin 2)) ≠ [⟨1, by omega⟩, ⟨0, by omega⟩] := by
    intro h
    have := congrArg (fun l : List (Fin 2) ↦ l[0]?) h
    simp at this
  have hc₁0 : c₁ = 0 := by
    have h := congrArg (fun f : FreeFock 2 ↦ f [⟨1, by omega⟩, ⟨0, by omega⟩]) hzero
    simpa [w₁, w₂, Finsupp.single_apply, hne] using h
  rw [hc₁0, zero_smul] at hc₁
  have hw₁0 : w₁ = 0 := e.injective (by rw [hc₁, map_zero])
  have h10 := congrArg (fun f : FreeFock 2 ↦ f [⟨0, by omega⟩, ⟨1, by omega⟩]) hw₁0
  simp [w₁, Finsupp.single_eq_same] at h10

/-! ### Occupation Numbers $\Phi_{m, n}$ and Combinatorics -/

/-- The set of occupation-number vectors $\Phi_{m, n} = \{ s \in \mathbb{N}^m \mid
\sum_{i=1}^m s_i = n \}$ for $n$ indistinguishable bosons in $m$ modes (`main.tex:400`). -/
abbrev Occupation (m n : ℕ) : Type := { s : Fin m → ℕ // ∑ i : Fin m, s i = n }

/-- Every occupation-number set $\Phi_{m, n}$ is finite. -/
noncomputable instance instFintypeOccupation (m n : ℕ) : Fintype (Occupation m n) :=
  Fintype.ofInjective
    (fun (I : Occupation m n) (i : Fin m) ↦ (⟨I.1 i, Nat.lt_succ_of_le (by
      calc
        I.1 i ≤ ∑ j : Fin m, I.1 j :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        _ = n := I.2)⟩ : Fin (n + 1)))
    (fun _ _ h ↦ Subtype.ext (funext fun i ↦ congrArg Fin.val (congrFun h i)))

/-- The occupation-number map $a : [m]^n \to \Phi_{m, n}$ counting how many times each mode
$j \in [m]$ appears in a word $X : \mathrm{Fin}\,n \to \mathrm{Fin}\,m$ (`main.tex:407-408`). -/
@[expose] def occOf {m n : ℕ} (X : Fin n → Fin m) : Occupation m n :=
  ⟨fun j ↦ (Finset.univ.filter fun i : Fin n ↦ X i = j).card, by
    have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin n)))
      (t := (Finset.univ : Finset (Fin m))) (f := X) (fun _ _ ↦ Finset.mem_univ _)
    simpa [Fintype.card_fin] using h.symm⟩

@[simp]
theorem occOf_val {m n : ℕ} (X : Fin n → Fin m) (j : Fin m) :
    (occOf X).1 j = (Finset.univ.filter fun i : Fin n ↦ X i = j).card :=
  rfl

theorem occOf_comp_perm {m n : ℕ} (X : Fin n → Fin m) (σ : Equiv.Perm (Fin n)) :
    occOf (X ∘ σ) = occOf X := by
  apply Subtype.ext
  funext j
  simp only [occOf_val, Function.comp_apply]
  refine Finset.card_bij (fun i _ ↦ σ i) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi
  · intro i₁ _ i₂ _ h
    exact σ.injective h
  · intro i hi
    refine ⟨σ.symm i, ?_, σ.apply_symm_apply i⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    simpa using hi

theorem occOf_eq_iff_exists_perm {m n : ℕ} (X Y : Fin n → Fin m) :
    occOf X = occOf Y ↔ ∃ σ : Equiv.Perm (Fin n), Y = X ∘ σ := by
  constructor
  · intro h
    have hcard : ∀ j : Fin m,
        Fintype.card { i : Fin n // Y i = j } = Fintype.card { i : Fin n // X i = j } := by
      intro j
      have hj := congrFun (congrArg Subtype.val h) j
      simpa only [occOf_val, Fintype.card_subtype] using hj.symm
    let eFiber : ∀ j : Fin m, { i : Fin n // Y i = j } ≃ { i : Fin n // X i = j } :=
      fun j ↦ Fintype.equivOfCardEq (hcard j)
    let σ : Equiv.Perm (Fin n) :=
      (Equiv.sigmaFiberEquiv Y).symm.trans
        ((Equiv.sigmaCongrRight eFiber).trans (Equiv.sigmaFiberEquiv X))
    refine ⟨σ, ?_⟩
    funext i
    change Y i = X ((Equiv.sigmaFiberEquiv X) ⟨Y i, eFiber (Y i) ⟨i, rfl⟩⟩)
    exact (eFiber (Y i) ⟨i, rfl⟩).2.symm
  · rintro ⟨σ, rfl⟩
    exact (occOf_comp_perm X σ).symm

/-- The occupation-number factorial product $N_I = \prod_{j=1}^m I_j!$ (`main.tex:412, 443`,
repaired from the printed typos $\prod \sqrt{I_j!}$ and $\prod S_j$). -/
def occFactorial {m : ℕ} (s : Fin m → ℕ) : ℕ :=
  ∏ j : Fin m, (s j).factorial

theorem occFactorial_eq {m : ℕ} (s : Fin m → ℕ) :
    occFactorial s = ∏ j : Fin m, (s j).factorial := by
  unfold occFactorial
  rfl

theorem occFactorial_comp_equiv {m k : ℕ} (e : Fin m ≃ Fin k) (s : Fin m → ℕ) :
    occFactorial (s ∘ e.symm) = occFactorial s := by
  unfold occFactorial
  exact Equiv.prod_comp e.symm (fun i ↦ (s i).factorial)

theorem occFactorial_pos {m : ℕ} (s : Fin m → ℕ) : 0 < occFactorial s :=
  Finset.prod_pos fun j _ ↦ Nat.factorial_pos (s j)

theorem occFactorial_ne_zero {m : ℕ} (s : Fin m → ℕ) : occFactorial s ≠ 0 :=
  (occFactorial_pos s).ne'

theorem occFactorial_append {m₁ m₂ : ℕ} (s₁ : Fin m₁ → ℕ) (s₂ : Fin m₂ → ℕ) :
    occFactorial (Fin.append s₁ s₂) = occFactorial s₁ * occFactorial s₂ := by
  unfold occFactorial
  rw [Fin.prod_univ_add]
  congr 1
  · refine Finset.prod_congr rfl fun i _ ↦ by simp
  · refine Finset.prod_congr rfl fun j _ ↦ by simp

/-- Occupation vector of an appended word over disjoint mode blocks equals the appended
occupation vector. -/
theorem occOf_wordAppend {m₁ m₂ n₁ n₂ : ℕ}
    (X₁ : Fin n₁ → Fin m₁) (X₂ : Fin n₂ → Fin m₂) :
    (occOf (Fin.append (Fin.castAdd m₂ ∘ X₁) (Fin.natAdd m₁ ∘ X₂))).1 =
      Fin.append (occOf X₁).1 (occOf X₂).1 := by
  funext j
  refine Fin.addCases ?_ ?_ j
  · intro j₁
    simp only [Fin.append_left, occOf_val]
    refine Finset.card_bij (fun i hi ↦ (⟨i.1, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      by_contra hge
      have hi' : i = Fin.natAdd n₁ ⟨i.1 - n₁, by omega⟩ := Fin.ext (by simp; omega)
      rw [hi', Fin.append_right] at hi
      have hv := congrArg Fin.val hi
      simp only [Function.comp_apply, Fin.val_natAdd, Fin.val_castAdd] at hv
      have := j₁.2
      omega⟩ : Fin n₁)) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      have hlt : i.1 < n₁ := by
        by_contra hge
        have hi' : i = Fin.natAdd n₁ ⟨i.1 - n₁, by omega⟩ := Fin.ext (by simp; omega)
        rw [hi', Fin.append_right] at hi
        have hv := congrArg Fin.val hi
        simp only [Function.comp_apply, Fin.val_natAdd, Fin.val_castAdd] at hv
        have := j₁.2
        omega
      have hi' : i = Fin.castAdd n₂ ⟨i.1, hlt⟩ := Fin.ext rfl
      rw [hi', Fin.append_left] at hi
      exact Fin.ext (by simpa using congrArg Fin.val hi)
    · intro i₁ _ i₂ _ h; exact Fin.ext (congrArg (Fin.val (n := n₁)) h)
    · intro i₁ hi₁
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁
      refine ⟨Fin.castAdd n₂ i₁, ?_, by ext; simp⟩
      simp [hi₁]
  · intro j₂
    simp only [Fin.append_right, occOf_val]
    refine Finset.card_bij (fun i hi ↦ (⟨i.1 - n₁, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      by_cases hlt : i.1 < n₁
      · have hi' : i = Fin.castAdd n₂ ⟨i.1, hlt⟩ := Fin.ext rfl
        rw [hi', Fin.append_left] at hi
        have hv := congrArg Fin.val hi
        simp only [Function.comp_apply, Fin.val_natAdd, Fin.val_castAdd] at hv
        have := (X₁ ⟨i.1, hlt⟩).2
        omega
      · omega⟩ : Fin n₂)) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      have hge : n₁ ≤ i.1 := by
        by_contra hlt
        have hi' : i = Fin.castAdd n₂ ⟨i.1, Nat.lt_of_not_le hlt⟩ := Fin.ext rfl
        rw [hi', Fin.append_left] at hi
        have hv := congrArg Fin.val hi
        simp only [Function.comp_apply, Fin.val_natAdd, Fin.val_castAdd] at hv
        have := (X₁ ⟨i.1, Nat.lt_of_not_le hlt⟩).2
        omega
      have hi' : i = Fin.natAdd n₁ ⟨i.1 - n₁, by omega⟩ := Fin.ext (by simp; omega)
      rw [hi', Fin.append_right] at hi
      have hv := congrArg Fin.val hi
      simp only [Function.comp_apply, Fin.val_natAdd] at hv
      exact Fin.ext (by omega)
    · intro i₁ hi₁ i₂ hi₂ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
      have hge₁ : n₁ ≤ i₁.1 := by
        by_contra hlt
        have hi' : i₁ = Fin.castAdd n₂ ⟨i₁.1, Nat.lt_of_not_le hlt⟩ := Fin.ext rfl
        rw [hi', Fin.append_left] at hi₁
        have hv := congrArg Fin.val hi₁
        simp only [Function.comp_apply, Fin.val_natAdd, Fin.val_castAdd] at hv
        have := (X₁ ⟨i₁.1, Nat.lt_of_not_le hlt⟩).2
        omega
      have hge₂ : n₁ ≤ i₂.1 := by
        by_contra hlt
        have hi' : i₂ = Fin.castAdd n₂ ⟨i₂.1, Nat.lt_of_not_le hlt⟩ := Fin.ext rfl
        rw [hi', Fin.append_left] at hi₂
        have hv := congrArg Fin.val hi₂
        simp only [Function.comp_apply, Fin.val_natAdd, Fin.val_castAdd] at hv
        have := (X₁ ⟨i₂.1, Nat.lt_of_not_le hlt⟩).2
        omega
      have hv : i₁.1 - n₁ = i₂.1 - n₁ := congrArg (Fin.val (n := n₂)) h
      exact Fin.ext (by omega)
    · intro i₂ hi₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₂
      refine ⟨Fin.natAdd n₁ i₂, ?_, by ext; simp⟩
      simp [hi₂]

/-- Canonical monotone word $\hat X \in a^{-1}(I)$ repeating each mode $j \in [m]$ exactly $I_j$
times in increasing order (`main.tex:446-448, 468`). -/
def canonicalWord : {m n : ℕ} → Occupation m n → (Fin n → Fin m)
  | 0, n, I => fun i ↦
    have hn : 0 = n := by simpa using I.2
    absurd (by have := i.2; omega : False) id
  | m + 1, n, I =>
    let rest : Occupation m (∑ j : Fin m, I.1 j.succ) := ⟨fun j ↦ I.1 j.succ, rfl⟩
    let hsum : I.1 0 + ∑ j : Fin m, I.1 j.succ = n := by
      simpa [Fin.sum_univ_succ] using I.2
    fun i ↦
      (Fin.append (fun _ : Fin (I.1 0) ↦ (0 : Fin (m + 1)))
        (fun t ↦ (canonicalWord rest t).succ)) (i.cast hsum.symm)

theorem occOf_canonicalWord {m n : ℕ} (I : Occupation m n) :
    occOf (canonicalWord I) = I := by
  induction m generalizing n with
  | zero =>
    apply Subtype.ext
    funext j
    exact Fin.elim0 j
  | succ m ih =>
    apply Subtype.ext
    funext j
    let rest : Occupation m (∑ t : Fin m, I.1 t.succ) := ⟨fun t ↦ I.1 t.succ, rfl⟩
    let hsum : I.1 0 + ∑ t : Fin m, I.1 t.succ = n := by
      simpa [Fin.sum_univ_succ] using I.2
    let e : Fin (I.1 0 + ∑ t : Fin m, I.1 t.succ) ≃ Fin n := finCongr hsum
    have hcard : (Finset.univ.filter fun i : Fin n ↦ canonicalWord I i = j).card =
        (Finset.univ.filter fun i : Fin (I.1 0 + ∑ t : Fin m, I.1 t.succ) ↦
          Fin.append (fun _ : Fin (I.1 0) ↦ (0 : Fin (m + 1)))
            (fun t ↦ (canonicalWord rest t).succ) i = j).card := by
      refine Finset.card_bij (fun i _ ↦ e.symm i) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        simpa [canonicalWord, e] using hi
      · intro i₁ _ i₂ _ h; exact e.symm.injective h
      · intro i hi
        refine ⟨e i, ?_, e.symm_apply_apply i⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        simpa [canonicalWord, e] using hi
    rw [occOf_val, hcard]
    refine Fin.cases ?_ ?_ j
    · refine (Finset.card_bij (fun i hi ↦ (⟨i.1, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        by_contra hge
        have hlt : i.1 - I.1 0 < ∑ t : Fin m, I.1 t.succ := by omega
        have hi_eq : i = Fin.natAdd (I.1 0) ⟨i.1 - I.1 0, hlt⟩ := Fin.ext (by simp; omega)
        rw [hi_eq, Fin.append_right] at hi
        exact Fin.succ_ne_zero _ hi⟩ : Fin (I.1 0))) ?_ ?_ ?_).trans
        (Fintype.card_fin (I.1 0))
      · intro i _; exact Finset.mem_univ _
      · intro i₁ _ i₂ _ h; exact Fin.ext (congrArg (Fin.val (n := I.1 0)) h)
      · intro k _
        refine ⟨Fin.castAdd _ k, ?_, by ext; simp⟩
        simp
    · intro j'
      have ihj := congrFun (congrArg Subtype.val (ih rest)) j'
      rw [occOf_val] at ihj
      rw [← ihj]
      refine Finset.card_bij (fun i hi ↦ (⟨i.1 - I.1 0, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        by_cases hlt : i.1 < I.1 0
        · have hi_eq : i = Fin.castAdd _ ⟨i.1, hlt⟩ := Fin.ext rfl
          rw [hi_eq, Fin.append_left] at hi
          exact absurd hi (Fin.succ_ne_zero _).symm
        · omega⟩ : Fin (∑ t : Fin m, I.1 t.succ))) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        have hge : I.1 0 ≤ i.1 := by
          by_contra hlt
          have hi_eq : i = Fin.castAdd _ ⟨i.1, Nat.lt_of_not_le hlt⟩ := Fin.ext rfl
          rw [hi_eq, Fin.append_left] at hi
          exact absurd hi (Fin.succ_ne_zero _).symm
        have hi_eq : i = Fin.natAdd (I.1 0) ⟨i.1 - I.1 0, by omega⟩ := Fin.ext (by simp; omega)
        rw [hi_eq, Fin.append_right] at hi
        exact Fin.succ_injective _ hi
      · intro i₁ hi₁ i₂ hi₂ h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
        have hge₁ : I.1 0 ≤ i₁.1 := by
          by_contra hlt
          have hi_eq : i₁ = Fin.castAdd _ ⟨i₁.1, Nat.lt_of_not_le hlt⟩ := Fin.ext rfl
          rw [hi_eq, Fin.append_left] at hi₁
          exact absurd hi₁ (Fin.succ_ne_zero _).symm
        have hge₂ : I.1 0 ≤ i₂.1 := by
          by_contra hlt
          have hi_eq : i₂ = Fin.castAdd _ ⟨i₂.1, Nat.lt_of_not_le hlt⟩ := Fin.ext rfl
          rw [hi_eq, Fin.append_left] at hi₂
          exact absurd hi₂ (Fin.succ_ne_zero _).symm
        have hv : i₁.1 - I.1 0 = i₂.1 - I.1 0 :=
          congrArg (Fin.val (n := ∑ t : Fin m, I.1 t.succ)) h
        exact Fin.ext (by omega)
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        refine ⟨Fin.natAdd (I.1 0) k, ?_, by ext; simp⟩
        simp [hk]

/-- Cardinality of $\Phi_{m, n}$ (`main.tex:401`): for $m + 1$ modes,
$|\Phi_{m+1, n}| = \binom{m + n}{n}$. -/
theorem card_occupation (m n : ℕ) :
    Fintype.card (Occupation (m + 1) n) = (m + n).choose n := by
  induction m generalizing n with
  | zero =>
    have huniq : Unique (Occupation 1 n) :=
      { default := ⟨fun _ ↦ n, by simp⟩
        uniq := fun I ↦ by
          apply Subtype.ext
          funext i
          fin_cases i
          simpa using I.2 }
    simp [Fintype.card_unique]
  | succ m ih =>
    let e : Occupation (m + 2) n ≃ Σ k : Fin (n + 1), Occupation (m + 1) (n - k.1) :=
      { toFun := fun I ↦
          ⟨⟨I.1 0, Nat.lt_succ_of_le (by
            have h := I.2
            rw [Fin.sum_univ_succ] at h
            omega)⟩,
           ⟨fun j ↦ I.1 j.succ, by
            have h := I.2
            rw [Fin.sum_univ_succ] at h
            dsimp only
            omega⟩⟩
        invFun := fun ⟨k, J⟩ ↦
          ⟨Fin.cons k.1 J.1, by
            rw [Fin.sum_univ_succ, Fin.cons_zero]
            simp only [Fin.cons_succ, J.2]
            have := k.2
            omega⟩
        left_inv := fun I ↦ by
          apply Subtype.ext
          funext i
          refine Fin.cases ?_ ?_ i <;> simp
        right_inv := fun ⟨k, J⟩ ↦ by
          ext <;> simp }
    rw [Fintype.card_congr e, Fintype.card_sigma]
    simp only [ih]
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ (m + (n - k)).choose (n - k))]
    have hrev : ∑ k ∈ Finset.range (n + 1), (m + (n - k)).choose (n - k) =
        ∑ r ∈ Finset.range (n + 1), (m + r).choose r := by
      refine Finset.sum_bij (fun k _ ↦ n - k) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_range] at hk ⊢; omega
      · intro k₁ hk₁ k₂ hk₂ h
        rw [Finset.mem_range] at hk₁ hk₂; omega
      · intro r hr
        rw [Finset.mem_range] at hr
        exact ⟨n - r, Finset.mem_range.mpr (by omega), by omega⟩
      · intro k _; rfl
    rw [hrev]
    clear e hrev
    induction n with
    | zero => simp
    | succ n ihn =>
      rw [Finset.sum_range_succ, ihn]
      have h1 : m + 1 + n = m + n + 1 := by omega
      have h2 : m + (n + 1) = m + n + 1 := by omega
      have h3 : m + 1 + (n + 1) = (m + n + 1) + 1 := by omega
      rw [h1, h2, h3, Nat.choose_succ_succ (m + n + 1) n]

/-- Cardinality of the permutation stabilizer $\{ \sigma \in S_n \mid X \circ \sigma = X \}$
equals $N_{a(X)} = \prod_j a(X)_j!$. -/
theorem card_perm_stab {m n : ℕ} (X : Fin n → Fin m) :
    Fintype.card { σ : Equiv.Perm (Fin n) // X ∘ σ = X } = occFactorial (occOf X).1 := by
  let e : { σ : Equiv.Perm (Fin n) // X ∘ σ = X } ≃
      ∀ j : Fin m, Equiv.Perm { i : Fin n // X i = j } :=
    { toFun := fun ⟨σ, hσ⟩ j ↦
        { toFun := fun ⟨i, hi⟩ ↦ ⟨σ i, by
            have := congrFun hσ i; simpa [Function.comp_apply, hi] using this⟩
          invFun := fun ⟨i, hi⟩ ↦ ⟨σ.symm i, by
            have := congrFun hσ (σ.symm i); simpa [Function.comp_apply, hi] using this.symm⟩
          left_inv := fun ⟨i, _⟩ ↦ Subtype.ext (σ.symm_apply_apply i)
          right_inv := fun ⟨i, _⟩ ↦ Subtype.ext (σ.apply_symm_apply i) }
      invFun := fun π ↦
        ⟨(Equiv.sigmaFiberEquiv X).symm.trans
          ((Equiv.sigmaCongrRight π).trans (Equiv.sigmaFiberEquiv X)), by
          funext i
          exact (π (X i) ⟨i, rfl⟩).2⟩
      left_inv := fun ⟨σ, _⟩ ↦ by
        apply Subtype.ext
        ext i
        rfl
      right_inv := fun π ↦ by
        funext j
        ext ⟨i, hi⟩
        subst hi
        rfl }
  rw [Fintype.card_congr e, Fintype.card_pi]
  unfold occFactorial
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Fintype.card_perm, occOf_val, Fintype.card_subtype]

/-- **Master orbit-stabilizer summation identity**: summing any function $f(X \circ \sigma)$ over
$\sigma \in S_n$ equals $N_I \sum_{Y \in a^{-1}(I)} f(Y)$, where $I = a(X)$. -/
theorem sum_perm_comp_eq_occFactorial_mul_sum_fiber {m n : ℕ} {R : Type*} [CommSemiring R]
    (I : Occupation m n) (X : Fin n → Fin m) (hX : occOf X = I)
    (f : (Fin n → Fin m) → R) :
    ∑ σ : Equiv.Perm (Fin n), f (X ∘ σ) =
      (occFactorial I.1 : R) * ∑ Y : { Y : Fin n → Fin m // occOf Y = I }, f Y.1 := by
  let φ : Equiv.Perm (Fin n) → { Y : Fin n → Fin m // occOf Y = I } :=
    fun σ ↦ ⟨X ∘ σ, by rw [occOf_comp_perm, hX]⟩
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := φ)
    (fun _ _ ↦ Finset.mem_univ _)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun Y _ ↦ ?_
  have hconst : ∀ σ ∈ Finset.univ.filter (fun σ ↦ φ σ = Y), f (X ∘ σ) = f Y.1 := by
    intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    exact congrArg f (congrArg Subtype.val hσ)
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hY : ∃ τ : Equiv.Perm (Fin n), Y.1 = X ∘ τ :=
    (occOf_eq_iff_exists_perm X Y.1).mp (hX.trans Y.2.symm)
  rcases hY with ⟨τ, hτ⟩
  have hcard : (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ φ σ = Y)).card =
      Fintype.card { ρ : Equiv.Perm (Fin n) // X ∘ ρ = X } := by
    rw [← Fintype.card_subtype]
    refine Fintype.card_congr
      { toFun := fun ⟨σ, hσ⟩ ↦ ⟨σ * τ⁻¹, by
          have hσ' : X ∘ σ = X ∘ τ := by
            simpa [φ, hτ] using congrArg Subtype.val hσ
          funext i
          change X (σ (τ⁻¹ i)) = X i
          have := congrFun hσ' (τ⁻¹ i)
          simpa [Function.comp_apply] using this⟩
        invFun := fun ⟨ρ, hρ⟩ ↦ ⟨ρ * τ, by
          apply Subtype.ext
          change X ∘ (ρ * τ) = Y.1
          rw [hτ]
          funext i
          change X (ρ (τ i)) = X (τ i)
          exact congrFun hρ (τ i)⟩
        left_inv := fun ⟨σ, _⟩ ↦ Subtype.ext (inv_mul_cancel_right σ τ)
        right_inv := fun ⟨ρ, _⟩ ↦ Subtype.ext (mul_inv_cancel_right ρ τ) }
  rw [hcard, card_perm_stab, hX]

/-- Fiber size identity $|a^{-1}(I)| \cdot N_I = n!$ (`main.tex:409, 465`). -/
theorem card_occFiber_mul_occFactorial {m n : ℕ} (I : Occupation m n) :
    Fintype.card { Y : Fin n → Fin m // occOf Y = I } * occFactorial I.1 = n.factorial := by
  have h := sum_perm_comp_eq_occFactorial_mul_sum_fiber (R := ℕ) I (canonicalWord I)
    (occOf_canonicalWord I) (fun _ ↦ 1)
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, Fintype.card_perm,
    Fintype.card_fin] at h
  linarith

end Papers.arxiv_2204_12985
