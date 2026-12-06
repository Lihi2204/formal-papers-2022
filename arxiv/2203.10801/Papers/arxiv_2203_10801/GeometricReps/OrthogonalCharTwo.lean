module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Albert Gevorgyan, "Towards the standard
   Majorana representations of 3-transposition groups", arXiv:2203.10801,
   https://arxiv.org/abs/2203.10801. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_10801.GeometricReps.SymplecticUnitary
public import Papers.arxiv_2203_10801.OrthogonalCharTwo.Bounds

import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Section 5.4: Orthogonal Geometrical Representations over $\mathbb{F}_2$

This module formalizes Subsection 5.4 (`main.tex`, lines 302–305)
of `arXiv:2203.10801`:

1. **`4 ∣ n` (`n = 4 * t + 4`, `main.tex:303`)**:
   the all-ones vector `onesVecF2 (4 * t)` is isotropic under `permSymmetricForm (4 * t)`
   (`permSymmetricForm_ones_mod_four`), so `permSymmetricForm` descends to
   `geomOrthF2FourMulQuotForm` on `GeomSympQuotSpace (2 * t + 1)` (`dim = n - 2`), yielding
   faithful transvection-preserving embeddings `geomOrthF2EightDvdPlusEmbed` (`8 ∣ n`, `n ≥ 8`,
   into $O_{n-2}^+(2)$) and `geomOrthF2FourModEightMinusEmbed` (`n ≡ 4 [MOD 8]`, `n ≥ 12`, into
   $O_{n-2}^-(2)$).
2. **`n ≡ 2 [MOD 4]` (`n = 4 * t + 2 ≥ 6`, `main.tex:304`)**:
   the ambient form `geomOrthF2Form (4 * t + 2) ε` (`Q(w_i) = ε`, `(w_i, w_j) = 1` for `i ≠ j`)
   alternates orthogonal `+`/`-` type with `ε ∈ {0, 1}`, yielding faithful transvection-preserving
   embeddings `geomOrthF2TwoModFourPlusEmbed` (into $O_n^+(2)$) and
   `geomOrthF2TwoModFourMinusEmbed` (into $O_n^-(2)$).
3. **`n ≡ 1 [MOD 4]` boundary counterexamples and repaired odd-`n` hyperplane embeddings
   (`main.tex:305`)**:
   - `permSymmetricForm_ones_two_mod_four`: for `n = 4 * t + 1`, `n + 1 = 4 * t + 2` satisfies
     `permSymmetricForm (4 * t + 2) (onesVecF2 (4 * t + 2)) = 1 ≠ 0` (`(n+1)n / 2 ≡ 1 (mod 2)`).
   - `not_exists_symEmbed_five_orthPlusF2_four`: for `n = 5`, no swap-preserving monomorphism
     `Equiv.Perm (Fin 5) →* O_4^+(2)` exists because $\varphi(O_4^+(2)) = 3$.
   - `geomOrthF2OddPlusEmbed` (`n = 2 * m + 1`, `m % 4 ∈ {0, 3}`, `m ≥ 3`) and
     `geomOrthF2OddMinusEmbed` (`n = 2 * m + 1`, `m % 4 ∈ {1, 2}`, `m ≥ 2`): faithful
     even-weight hyperplane embeddings of $S_n$ into $O_{n-1}^+(2)$ and $O_{n-1}^-(2)$.

## Main declarations

- `Papers.arxiv_2203_10801.permSymmetricForm_ones_mod_four`
- `Papers.arxiv_2203_10801.geomOrthF2FourMulQuotForm`
- `Papers.arxiv_2203_10801.geomOrthF2EightDvdPlusEmbed`,
  `Papers.arxiv_2203_10801.geomOrthF2FourModEightMinusEmbed`
- `Papers.arxiv_2203_10801.geomOrthF2Form`,
  `Papers.arxiv_2203_10801.geomOrthF2TwoModFourPlusEmbed`,
  `Papers.arxiv_2203_10801.geomOrthF2TwoModFourMinusEmbed`
- `Papers.arxiv_2203_10801.permSymmetricForm_ones_two_mod_four`,
  `Papers.arxiv_2203_10801.not_exists_symEmbed_five_orthPlusF2_four`
- `Papers.arxiv_2203_10801.geomOrthF2OddPlusEmbed`,
  `Papers.arxiv_2203_10801.geomOrthF2OddMinusEmbed`

## Source correspondence

- `main.tex`, Subsection 5.4 (lines 302–305).

## Formalization Notes

- `main.tex:305` writes $Q(v_1 + \dots + v_{n+1}) = \frac{(n+1)n}{4} = 0 \in \mathbb{Z}_2$ for
  $n \equiv 1 \pmod 4$, sets $W' = \{w_1 + \dots + w_{n+1}\}$ (missing orthogonal-complement
  notation), and claims an embedding of $S_n$ into $O_{n-1}^\epsilon(2)$ without restricting the
  sign $\epsilon$ (which fails at $n = 5, \epsilon = +$ since $\varphi(O_4^+(2)) = 3$). We
  formalize both boundary refutations (`permSymmetricForm_ones_two_mod_four`,
  `not_exists_symEmbed_five_orthPlusF2_four`) and the repaired odd-$n$ even-weight hyperplane
  embeddings (`geomOrthF2OddPlusEmbed`, `geomOrthF2OddMinusEmbed`).
-/

@[expose] public section

open QuadraticMap TauCeti.QuadraticMap

namespace Papers.arxiv_2203_10801

section OrthogonalF2Geom

private lemma fact_prime_two_geom_orth : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
attribute [local instance] fact_prime_two_geom_orth

private lemma zmod2_zero_geom : (2 : ZMod 2) = 0 := rfl

private lemma zmod2_mul_self_geom (a : ZMod 2) : a * a = a := by
  rcases zmod2_cases a with rfl | rfl <;> rfl

/-- Transport a swap-preserving permutation representation along `e : Q₁.IsometryEquiv Q₂`. -/
noncomputable def transportPermOrthF2 {V₁ V₂ : Type*} [AddCommGroup V₁] [Module (ZMod 2) V₁]
    [AddCommGroup V₂] [Module (ZMod 2) V₂] {Q₁ : QuadraticForm (ZMod 2) V₁}
    {Q₂ : QuadraticForm (ZMod 2) V₂} (e : Q₁.IsometryEquiv Q₂) {n : ℕ}
    (f : Equiv.Perm (Fin n) →* orthogonalGroup Q₁) :
    Equiv.Perm (Fin n) →* orthogonalGroup Q₂ :=
  (transpositionMulEquivOfIsometryEquiv e).toMulEquiv.toMonoidHom.comp f

theorem transportPermOrthF2_isSwap_mem {V₁ V₂ : Type*} [AddCommGroup V₁] [Module (ZMod 2) V₁]
    [AddCommGroup V₂] [Module (ZMod 2) V₂] {Q₁ : QuadraticForm (ZMod 2) V₁}
    {Q₂ : QuadraticForm (ZMod 2) V₂} {e : Q₁.IsometryEquiv Q₂} {n : ℕ}
    {f : Equiv.Perm (Fin n) →* orthogonalGroup Q₁}
    (hf : ∀ {τ : Equiv.Perm (Fin n)}, τ.IsSwap → f τ ∈ orthTransvectionSetF2 Q₁)
    {τ : Equiv.Perm (Fin n)} (hτ : τ.IsSwap) :
    transportPermOrthF2 e f τ ∈ orthTransvectionSetF2 Q₂ :=
  (transpositionMulEquivOfIsometryEquiv e).apply_mem_iff.mpr (hf hτ)

theorem transportPermOrthF2_swap_ne {V₁ V₂ : Type*} [AddCommGroup V₁] [Module (ZMod 2) V₁]
    [AddCommGroup V₂] [Module (ZMod 2) V₂] {Q₁ : QuadraticForm (ZMod 2) V₁}
    {Q₂ : QuadraticForm (ZMod 2) V₂} {e : Q₁.IsometryEquiv Q₂} {n : ℕ} (hn : 3 ≤ n)
    {f : Equiv.Perm (Fin n) →* orthogonalGroup Q₁}
    (hne : f (Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩) ≠
      f (Equiv.swap ⟨0, by omega⟩ ⟨2, by omega⟩)) :
    transportPermOrthF2 e f (Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩) ≠
      transportPermOrthF2 e f (Equiv.swap ⟨0, by omega⟩ ⟨2, by omega⟩) :=
  fun heq ↦ hne ((transpositionMulEquivOfIsometryEquiv e).injective heq)

/-! ### 1. Step identity on `onesVecF2` and Subsection 5.4 (`4 ∣ n`, `main.tex:303`) -/

private lemma permSymmetricForm_ones_succ (N : ℕ) :
    permSymmetricForm (N + 1) (onesVecF2 (N + 1)) =
      permSymmetricForm N (onesVecF2 N) + (N : ZMod 2) := by
  rw [permSymmetricForm_apply, permSymmetricForm_apply, Fin.sum_univ_castSucc]
  have hlast_row : (∑ j : Fin (N + 1),
      if (Fin.last N).1 < j.1 then onesVecF2 (N + 1) (Fin.last N) * onesVecF2 (N + 1) j else 0) =
      0 :=
    Finset.sum_eq_zero fun j _ ↦ ite_eq_right (by have := j.2; dsimp only [Fin.val_last]; omega)
  rw [hlast_row, add_zero]
  have hinit : (∑ i : Fin N, ∑ j : Fin (N + 1),
      if i.castSucc.1 < j.1 then onesVecF2 (N + 1) i.castSucc * onesVecF2 (N + 1) j else 0) =
      ∑ i : Fin N, ((∑ j : Fin N,
        if i.1 < j.1 then onesVecF2 N i * onesVecF2 N j else 0) + 1) :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, i.2, ↓reduceIte, onesVecF2_apply, mul_one]
  rw [hinit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]

private lemma permSymmetricForm_ones_add_four (N : ℕ) :
    permSymmetricForm (N + 4) (onesVecF2 (N + 4)) = permSymmetricForm N (onesVecF2 N) := by
  rw [show N + 4 = N + 1 + 1 + 1 + 1 by omega, permSymmetricForm_ones_succ,
    permSymmetricForm_ones_succ, permSymmetricForm_ones_succ, permSymmetricForm_ones_succ]
  push_cast
  linear_combination (2 * (N : ZMod 2) + 3) * zmod2_zero_geom

/-- **`main.tex:303`**: when `4 ∣ n`, `Q(w_1 + ... + w_n) = n(n-1)/2 = 0` in `ZMod 2`. -/
theorem permSymmetricForm_ones_mod_four (t : ℕ) :
    permSymmetricForm (4 * t) (onesVecF2 (4 * t)) = 0 := by
  induction t with
  | zero => simp [permSymmetricForm_apply]
  | succ t ih =>
    rw [show 4 * (t + 1) = 4 * t + 4 by omega, permSymmetricForm_ones_add_four, ih]

/-- **`main.tex:305` boundary counterexample**: when `n = 4 * t + 1`, `n + 1 = 4 * t + 2` has
`permSymmetricForm (4 * t + 2) (onesVecF2 (4 * t + 2)) = 1 ≠ 0`. -/
theorem permSymmetricForm_ones_two_mod_four (t : ℕ) :
    permSymmetricForm (4 * t + 2) (onesVecF2 (4 * t + 2)) = 1 := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [show 4 * (t + 1) + 2 = (4 * t + 2) + 4 by omega, permSymmetricForm_ones_add_four, ih]

private lemma onesEvenF2_coe (m : ℕ) : (onesEvenF2 m).1 = onesVecF2 (2 * m + 2) := rfl

private lemma geomSympSect_coe (m : ℕ) (u : permEvenSubspace (2 * m + 1)) :
    (geomSympSect m u).1 = @Fin.snoc (2 * m + 1) (fun _ ↦ ZMod 2) u.1 0 := rfl

private lemma pairEvenVecF2_coe {N : ℕ} {i j : Fin N} (hij : i ≠ j) :
    (pairEvenVecF2 i j hij).1 = Pi.single i 1 + Pi.single j 1 := rfl

/-- Induced quadratic form on `GeomSympQuotSpace (2 * t + 1)` (`n = 4 * (t + 1)`,
`dim = 4 * t + 2 = n - 2`, `main.tex:303`). -/
noncomputable def geomOrthF2FourMulQuotForm (t : ℕ) :
    QuadraticForm (ZMod 2) (GeomSympQuotSpace (2 * t + 1)) :=
  (permEvenForm (2 * (2 * t + 1) + 1)).comp (geomSympQuotModelEquiv (2 * t + 1)).toLinearMap

@[simp] theorem geomOrthF2FourMulQuotForm_mk (t : ℕ)
    (x : permEvenSubspace (2 * (2 * t + 1) + 2)) :
    geomOrthF2FourMulQuotForm t (Submodule.Quotient.mk x) =
      permSymmetricForm (2 * (2 * t + 1) + 2) x.1 := by
  let m := 2 * t + 1
  change permSymmetricForm (2 * m + 1) (geomSympProj m x).1 = permSymmetricForm (2 * m + 2) x.1
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (geomSympSect_proj_sub_mem m x)
  have hx_eq : x.1 = (geomSympSect m (geomSympProj m x)).1 + c • onesVecF2 (2 * m + 2) := by
    ext i
    have hi := congrFun (congrArg Subtype.val hc) i
    simp only [Submodule.coe_smul, Submodule.coe_sub, Pi.smul_apply, Pi.sub_apply,
      onesEvenF2_coe, smul_eq_mul] at hi
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination hi - c * onesVecF2 (2 * m + 2) i * zmod2_zero_geom
  have hsnoc : permSymmetricForm (2 * m + 2) (geomSympSect m (geomSympProj m x)).1 =
      permSymmetricForm (2 * m + 1) (geomSympProj m x).1 := by
    let su : Fin (2 * m + 2) → ZMod 2 :=
      @Fin.snoc (2 * m + 1) (fun _ ↦ ZMod 2) (geomSympProj m x).1 0
    change permSymmetricForm (2 * m + 2) su = _
    rw [permSymmetricForm_apply, permSymmetricForm_apply, Fin.sum_univ_castSucc]
    have hlast : (∑ j : Fin (2 * m + 2),
        if (Fin.last (2 * m + 1)).1 < j.1 then su (Fin.last (2 * m + 1)) * su j else 0) = 0 :=
      Finset.sum_eq_zero fun j _ ↦
        ite_eq_right (by have := j.2; dsimp only [Fin.val_last]; omega)
    rw [hlast, add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fin.sum_univ_castSucc]
    have hslast : su (Fin.last (2 * m + 1)) = 0 := Fin.snoc_last (α := fun _ ↦ ZMod 2) 0 _
    rw [hslast, mul_zero, ite_self, add_zero]
    exact Finset.sum_congr rfl fun j _ ↦ by
      simp [su, Fin.snoc_castSucc (α := fun _ ↦ ZMod 2)]
  rw [hx_eq, QuadraticMap.map_add (permSymmetricForm (2 * m + 2)),
    QuadraticMap.map_smul (permSymmetricForm (2 * m + 2)), ← polarBilin_apply_apply,
    LinearMap.map_smul, smul_eq_mul, smul_eq_mul]
  have honesQ : permSymmetricForm (2 * m + 2) (onesVecF2 (2 * m + 2)) = 0 := by
    have h4 := permSymmetricForm_ones_mod_four (t + 1)
    rwa [show 4 * (t + 1) = 2 * m + 2 by omega] at h4
  have hpol : (permSymmetricForm (2 * m + 2)).polarBilin
      (geomSympSect m (geomSympProj m x)).1 (onesVecF2 (2 * m + 2)) = 0 := by
    have h1 := geomSympAmbientForm_ones_right m (geomSympSect m (geomSympProj m x)).1
    rw [geomSympAmbientForm_apply, ← polarBilin_permSymmetricForm] at h1
    exact h1.trans ((mem_permEvenSubspace_iff _).mp (geomSympSect m (geomSympProj m x)).2)
  rw [honesQ, hpol, mul_zero, mul_zero, add_zero, add_zero, hsnoc]

private lemma permSymmetricForm_pair_ne {N : ℕ} {i j : Fin N} (hij : i ≠ j) :
    permSymmetricForm N (Pi.single i 1 + Pi.single j 1) = 1 := by
  rw [QuadraticMap.map_add (permSymmetricForm N), ← polarBilin_apply_apply,
    polarBilin_permSymmetricForm]
  have hsingle : ∀ a : Fin N, permSymmetricForm N (Pi.single a 1) = 0 := fun a ↦ by
    rw [permSymmetricForm_apply]
    refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun s _ ↦ ?_
    split_ifs with hrs
    · by_cases hra : r = a
      · subst hra; simp [Fin.ne_of_val_ne (by omega : s.1 ≠ r.1)]
      · simp [hra]
    · rfl
  rw [hsingle i, hsingle j, sum_pi_single_apply, sum_pi_single_apply, one_mul, Finset.sum_eq_zero]
  · simp
  · intro k _; by_cases hki : k = i
    · subst hki; simp [hij]
    · simp [hki]

private lemma permSymmetricForm_pairEvenVecF2 {N : ℕ} {i j : Fin N} (hij : i ≠ j) :
    permSymmetricForm N (pairEvenVecF2 i j hij).1 = 1 := by
  rw [pairEvenVecF2_coe]; exact permSymmetricForm_pair_ne hij

/-- Orthogonal permutation homomorphism on `GeomSympQuotSpace (2 * t + 1)` (`main.tex:303`). -/
noncomputable def geomOrthF2FourMulQuotHom (t : ℕ) :
    Equiv.Perm (Fin (2 * (2 * t + 1) + 2)) →* orthogonalGroup (geomOrthF2FourMulQuotForm t) where
  toFun τ := ⟨geomSympQuotEquiv (2 * t + 1) τ,
    TauCeti.QuadraticMap.mem_orthogonalGroup_iff.mpr fun q ↦
      Submodule.Quotient.induction_on _ q fun x ↦ by
        let fx : permEvenSubspace (2 * (2 * t + 1) + 2) :=
          ⟨permCoordEquiv (ZMod 2) (2 * (2 * t + 1) + 2) τ x.1, by
            rw [mem_permEvenSubspace_iff, sum_permCoordEquiv]
            exact (mem_permEvenSubspace_iff x.1).mp x.2⟩
        change geomOrthF2FourMulQuotForm t (Submodule.Quotient.mk fx) =
          geomOrthF2FourMulQuotForm t (Submodule.Quotient.mk x)
        rw [geomOrthF2FourMulQuotForm_mk, geomOrthF2FourMulQuotForm_mk]
        have hperm : ∀ σ : Equiv.Perm (Fin (2 * (2 * t + 1) + 2)),
            ∀ y : Fin (2 * (2 * t + 1) + 2) → ZMod 2,
              permSymmetricForm (2 * (2 * t + 1) + 2)
                (permCoordEquiv (ZMod 2) (2 * (2 * t + 1) + 2) σ y) =
                permSymmetricForm (2 * (2 * t + 1) + 2) y := by
          intro σ y
          induction σ using Equiv.Perm.swap_induction_on with
          | one => simp
          | swap_mul ρ a b hab ih =>
            rw [permCoordEquiv_mul]
            change permSymmetricForm (2 * (2 * t + 1) + 2)
              (permCoordEquiv (ZMod 2) (2 * (2 * t + 1) + 2) (Equiv.swap a b)
                (permCoordEquiv (ZMod 2) (2 * (2 * t + 1) + 2) ρ y)) = _
            set z := permCoordEquiv (ZMod 2) (2 * (2 * t + 1) + 2) ρ y
            have hsw : permCoordEquiv (ZMod 2) (2 * (2 * t + 1) + 2) (Equiv.swap a b) z =
                z + (z a + z b) • (Pi.single a 1 + Pi.single b 1) := by
              ext k; simp only [permCoordEquiv_apply, Equiv.swap_inv, Pi.add_apply, Pi.smul_apply,
                smul_eq_mul]
              by_cases hka : k = a
              · subst k; simp only [Equiv.swap_apply_left, Pi.single_apply, ↓reduceIte,
                  ite_eq_right hab, add_zero, mul_one]
                rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
              · by_cases hkb : k = b
                · subst k; simp only [Equiv.swap_apply_right, Pi.single_apply,
                    ite_eq_right hab.symm, ↓reduceIte, zero_add, mul_one]
                  rw [add_comm (z a) (z b), ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
                · simp [Equiv.swap_apply_of_ne_of_ne hka hkb, hka, hkb]
            rw [hsw, QuadraticMap.map_add (permSymmetricForm (2 * (2 * t + 1) + 2)),
              QuadraticMap.map_smul (permSymmetricForm (2 * (2 * t + 1) + 2)),
              ← polarBilin_apply_apply, LinearMap.map_smul, smul_eq_mul, smul_eq_mul,
              polarBilin_permSymmetricForm]
            have hsum_ab : (∑ i : Fin (2 * (2 * t + 1) + 2),
                ((Pi.single a 1 + Pi.single b 1 : Fin _ → ZMod 2) i)) = 0 := by
              rw [Pi.add_def, Finset.sum_add_distrib, sum_pi_single_apply, sum_pi_single_apply]
              exact CharTwo.add_self_eq_zero 1
            have hdot : (∑ i : Fin (2 * (2 * t + 1) + 2),
                z i * ((Pi.single a 1 + Pi.single b 1 : Fin _ → ZMod 2) i)) = z a + z b := by
              simp_rw [Pi.add_apply, mul_add, Finset.sum_add_distrib]
              congr 1 <;> [rw [Finset.sum_eq_single a]; rw [Finset.sum_eq_single b]] <;>
                simp (config := { contextual := true })
            rw [hsum_ab, mul_zero, zero_add, hdot, permSymmetricForm_pair_ne hab, mul_one,
              zmod2_mul_self_geom, add_assoc, CharTwo.add_self_eq_zero, add_zero, ih]
        exact hperm τ x.1⟩
  map_one' := Subtype.ext (LinearEquiv.ext fun q ↦
    DFunLike.congr_fun (congrArg Subtype.val (map_one (geomSympQuotHom (2 * t + 1)))) q)
  map_mul' a b := Subtype.ext (LinearEquiv.ext fun q ↦
    DFunLike.congr_fun (congrArg Subtype.val (map_mul (geomSympQuotHom (2 * t + 1)) a b)) q)

lemma geomOrthF2FourMulQuotHom_isSwap_mem (t : ℕ) {τ : Equiv.Perm (Fin (2 * (2 * t + 1) + 2))}
    (hτ : τ.IsSwap) :
    geomOrthF2FourMulQuotHom t τ ∈ orthTransvectionSetF2 (geomOrthF2FourMulQuotForm t) := by
  rcases hτ with ⟨i, j, hij, rfl⟩
  let v : GeomSympQuotSpace (2 * t + 1) := Submodule.Quotient.mk (pairEvenVecF2 i j hij)
  have hv : geomOrthF2FourMulQuotForm t v = 1 := by
    rw [geomOrthF2FourMulQuotForm_mk]
    exact permSymmetricForm_pairEvenVecF2 hij
  refine ⟨v, hv, Subtype.ext (LinearEquiv.ext fun q ↦ ?_)⟩
  have hsymp := congrArg (fun g : (geomSympQuotForm (2 * t + 1)).isometryGroup ↦ g.1 q)
    (geomSympQuotHom_swap (2 * t + 1) hij)
  dsimp only [geomOrthF2FourMulQuotHom, MonoidHom.coe_mk, OneHom.coe_mk]
  change (geomSympQuotHom (2 * t + 1) (Equiv.swap i j)).1 q = _
  rw [hsymp, coe_symplecticTransvectionElem, LinearMap.BilinForm.symplecticTransvection_apply,
    one_mul, orthTransvectionF2_apply]
  have hpol : (geomOrthF2FourMulQuotForm t).polarBilin v q = geomSympQuotForm (2 * t + 1) v q :=
    Submodule.Quotient.induction_on _ q fun x ↦ by
      rw [polarBilin_apply_apply, QuadraticMap.polar, ← Submodule.Quotient.mk_add,
        geomOrthF2FourMulQuotForm_mk, geomOrthF2FourMulQuotForm_mk, geomOrthF2FourMulQuotForm_mk,
        geomSympQuotForm_mk, geomSympAmbientForm_apply, ← polarBilin_permSymmetricForm,
        polarBilin_apply_apply, QuadraticMap.polar]
      rfl
  rw [hpol]

lemma geomOrthF2FourMulQuotHom_injective {t : ℕ} (ht : 1 ≤ t) :
    Function.Injective (geomOrthF2FourMulQuotHom t) := by
  refine injective_of_perm_five_le_swap_ne (by omega) _ fun heq ↦ ?_
  let i₀ : Fin (2 * (2 * t + 1) + 2) := ⟨0, by omega⟩
  let i₁ : Fin (2 * (2 * t + 1) + 2) := ⟨1, by omega⟩
  let i₂ : Fin (2 * (2 * t + 1) + 2) := ⟨2, by omega⟩
  have h01 : i₀ ≠ i₁ := Fin.ne_of_val_ne (by dsimp only [i₀, i₁]; omega)
  have h02 : i₀ ≠ i₂ := Fin.ne_of_val_ne (by dsimp only [i₀, i₂]; omega)
  have hquot : geomSympQuotHom (2 * t + 1) (Equiv.swap i₀ i₁) =
      geomSympQuotHom (2 * t + 1) (Equiv.swap i₀ i₂) :=
    Subtype.ext (LinearEquiv.ext fun q ↦ DFunLike.congr_fun (congrArg Subtype.val heq) q)
  rw [geomSympQuotHom_swap _ h01, geomSympQuotHom_swap _ h02] at hquot
  have hv_eq := (symplecticTransvection_eq_iff (isAlt_geomSympQuotForm _)
    (nondegenerate_geomSympQuotForm _) _ _).mp (congrArg Subtype.val hquot)
  rw [Submodule.Quotient.eq, Submodule.mem_span_singleton] at hv_eq
  obtain ⟨c, hc⟩ := hv_eq
  rcases zmod2_cases c with rfl | rfl
  · have h1 := congrFun (congrArg Subtype.val hc) i₁
    have h10 : i₁ ≠ i₀ := h01.symm
    have h12 : i₁ ≠ i₂ := Fin.ne_of_val_ne (by dsimp only [i₁, i₂]; omega)
    simp only [zero_smul, Submodule.coe_zero, Submodule.coe_sub, Pi.zero_apply, Pi.sub_apply,
      pairEvenVecF2_coe, Pi.add_apply, Pi.single_apply, h10, h12, ↓reduceIte] at h1
    simp at h1
  · let i₃ : Fin (2 * (2 * t + 1) + 2) := ⟨3, by omega⟩
    have h3 := congrFun (congrArg Subtype.val hc) i₃
    have h30 : i₃ ≠ i₀ := Fin.ne_of_val_ne (by dsimp only [i₃, i₀]; omega)
    have h31 : i₃ ≠ i₁ := Fin.ne_of_val_ne (by dsimp only [i₃, i₁]; omega)
    have h32 : i₃ ≠ i₂ := Fin.ne_of_val_ne (by dsimp only [i₃, i₂]; omega)
    simp only [one_smul, Submodule.coe_sub, Pi.sub_apply, onesEvenF2_coe, onesVecF2_apply,
      pairEvenVecF2_coe, Pi.add_apply, Pi.single_apply, h30, h31, h32, ↓reduceIte] at h3
    simp at h3

/-- Isometry equivalence identifying `geomOrthF2FourMulQuotForm (2 * s + 1)` with
`QuadraticForm.stdPlusZMod2 (2 * (2 * s + 1) + 1)`. -/
noncomputable def geomOrthF2EightDvdPlusIso (s : ℕ) :
    (geomOrthF2FourMulQuotForm (2 * s + 1)).IsometryEquiv
      (QuadraticForm.stdPlusZMod2 (2 * (2 * s + 1) + 1)) := by
  have hmodel : (geomOrthF2FourMulQuotForm (2 * s + 1)).Equivalent
      (permEvenForm (2 * (2 * (2 * s + 1) + 1) + 1)) :=
    ⟨{ toLinearEquiv := geomSympQuotModelEquiv (2 * (2 * s + 1) + 1), map_app' := fun _ ↦ rfl }⟩
  have hodd : (permEvenForm (2 * (2 * (2 * s + 1) + 1) + 1)).Equivalent
      (QuadraticForm.stdPlusZMod2 (2 * (2 * s + 1) + 1)) := by
    have h := equivalent_permEvenForm_odd (2 * (2 * s + 1) + 1) (by omega)
    rwa [ite_eq_left (Or.inr (by omega))] at h
  exact Classical.choice (hmodel.trans hodd)

/-- **Subsection 5.4 (`8 ∣ n`, `n = 8 * (s + 1) ≥ 8`, `main.tex:303`)**:
faithful swap-preserving embedding of `S_{8(s+1)}` into $O_{8s+6}^+(2)$. -/
noncomputable def geomOrthF2EightDvdPlusEmbed (s : ℕ) :
    Equiv.Perm (Fin (2 * (2 * (2 * s + 1) + 1) + 2)) →*
      orthogonalGroup (QuadraticForm.stdPlusZMod2 (2 * (2 * s + 1) + 1)) :=
  transportPermOrthF2 (geomOrthF2EightDvdPlusIso s) (geomOrthF2FourMulQuotHom (2 * s + 1))

theorem geomOrthF2EightDvdPlusEmbed_isSwap_mem (s : ℕ)
    {τ : Equiv.Perm (Fin (2 * (2 * (2 * s + 1) + 1) + 2))} (hτ : τ.IsSwap) :
    geomOrthF2EightDvdPlusEmbed s τ ∈
      orthTransvectionSetF2 (QuadraticForm.stdPlusZMod2 (2 * (2 * s + 1) + 1)) := by
  dsimp only [geomOrthF2EightDvdPlusEmbed]
  exact transportPermOrthF2_isSwap_mem (fun h ↦ geomOrthF2FourMulQuotHom_isSwap_mem _ h) hτ

theorem geomOrthF2EightDvdPlusEmbed_injective (s : ℕ) :
    Function.Injective (geomOrthF2EightDvdPlusEmbed s) := by
  dsimp only [geomOrthF2EightDvdPlusEmbed, transportPermOrthF2]
  exact (transpositionMulEquivOfIsometryEquiv _).injective.comp
    (geomOrthF2FourMulQuotHom_injective (t := 2 * s + 1) (by omega))

/-- Isometry equivalence identifying `geomOrthF2FourMulQuotForm (2 * s)` with
`QuadraticForm.stdMinusZMod2 (2 * (2 * s))`. -/
noncomputable def geomOrthF2FourModEightMinusIso (s : ℕ) :
    (geomOrthF2FourMulQuotForm (2 * s)).IsometryEquiv
      (QuadraticForm.stdMinusZMod2 (2 * (2 * s))) := by
  have hmodel : (geomOrthF2FourMulQuotForm (2 * s)).Equivalent
      (permEvenForm (2 * (2 * (2 * s) + 1) + 1)) :=
    ⟨{ toLinearEquiv := geomSympQuotModelEquiv (2 * (2 * s) + 1), map_app' := fun _ ↦ rfl }⟩
  have hodd : (permEvenForm (2 * (2 * (2 * s) + 1) + 1)).Equivalent
      (QuadraticForm.stdMinusZMod2 (2 * (2 * s))) := by
    have h := equivalent_permEvenForm_odd (2 * (2 * s) + 1) (by omega)
    rw [ite_eq_right (by omega)] at h
    simpa using h
  exact Classical.choice (hmodel.trans hodd)

/-- **Subsection 5.4 (`n ≡ 4 [MOD 8]`, `n = 8 * s + 4`, `s ≥ 1`, `main.tex:303`)**:
swap-preserving embedding of `S_{8s+4}` into $O_{8s+2}^-(2)$, injective for `1 ≤ s` (`n ≥ 12`). -/
noncomputable def geomOrthF2FourModEightMinusEmbed (s : ℕ) :
    Equiv.Perm (Fin (2 * (2 * (2 * s) + 1) + 2)) →*
      orthogonalGroup (QuadraticForm.stdMinusZMod2 (2 * (2 * s))) :=
  transportPermOrthF2 (geomOrthF2FourModEightMinusIso s) (geomOrthF2FourMulQuotHom (2 * s))

theorem geomOrthF2FourModEightMinusEmbed_isSwap_mem (s : ℕ)
    {τ : Equiv.Perm (Fin (2 * (2 * (2 * s) + 1) + 2))} (hτ : τ.IsSwap) :
    geomOrthF2FourModEightMinusEmbed s τ ∈
      orthTransvectionSetF2 (QuadraticForm.stdMinusZMod2 (2 * (2 * s))) := by
  dsimp only [geomOrthF2FourModEightMinusEmbed]
  exact transportPermOrthF2_isSwap_mem (fun h ↦ geomOrthF2FourMulQuotHom_isSwap_mem _ h) hτ

theorem geomOrthF2FourModEightMinusEmbed_injective {s : ℕ} (hs : 1 ≤ s) :
    Function.Injective (geomOrthF2FourModEightMinusEmbed s) := by
  dsimp only [geomOrthF2FourModEightMinusEmbed, transportPermOrthF2]
  exact (transpositionMulEquivOfIsometryEquiv _).injective.comp
    (geomOrthF2FourMulQuotHom_injective (t := 2 * s) (by omega))

/-! ### 2. Subsection 5.4 (`n ≡ 2 [MOD 4]`, `n = 4 * t + 2`, `main.tex:304`) -/

/-- Ambient quadratic form `Q(w_i) = ε`, `(w_i, w_j) = 1` (`i ≠ j`) on `Fin N → ZMod 2`
(`main.tex:304`). -/
def geomOrthF2Form (N : ℕ) (ε : ZMod 2) : QuadraticForm (ZMod 2) (Fin N → ZMod 2) :=
  permSymmetricForm N + ε • ∑ i : Fin N, QuadraticMap.proj (R := ZMod 2) (A := ZMod 2) i i

@[simp, grind =] theorem geomOrthF2Form_apply (N : ℕ) (ε : ZMod 2) (x : Fin N → ZMod 2) :
    geomOrthF2Form N ε x = permSymmetricForm N x + ε * ∑ i : Fin N, x i * x i := by
  simp [geomOrthF2Form, sum_apply, smul_eq_mul]

lemma polarBilin_geomOrthF2Form (N : ℕ) (ε : ZMod 2) (x y : Fin N → ZMod 2) :
    (geomOrthF2Form N ε).polarBilin x y =
      (∑ i : Fin N, x i) * (∑ j : Fin N, y j) + ∑ i : Fin N, x i * y i := by
  rw [← polarBilin_permSymmetricForm, polarBilin_apply_apply, polarBilin_apply_apply,
    QuadraticMap.polar, QuadraticMap.polar, geomOrthF2Form_apply, geomOrthF2Form_apply,
    geomOrthF2Form_apply]
  have hdiag : (∑ i : Fin N, (x + y) i * (x + y) i) =
      (∑ i : Fin N, x i * x i) + ∑ i : Fin N, y i * y i := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Pi.add_apply, zmod2_mul_self_geom]
  rw [hdiag]; ring

lemma geomOrthF2Form_pair_ne {N : ℕ} (ε : ZMod 2) {i j : Fin N} (hij : i ≠ j) :
    geomOrthF2Form N ε (Pi.single i 1 + Pi.single j 1) = 1 := by
  rw [geomOrthF2Form_apply]
  have hp : permSymmetricForm N (Pi.single i 1 + Pi.single j 1) = 1 :=
    permSymmetricForm_pair_ne hij
  have hsq : (∑ k : Fin N,
      ((Pi.single i 1 + Pi.single j 1 : Fin N → ZMod 2) k) *
      ((Pi.single i 1 + Pi.single j 1 : Fin N → ZMod 2) k)) = 0 := by
    simp_rw [zmod2_mul_self_geom]
    rw [Pi.add_def, Finset.sum_add_distrib, sum_pi_single_apply, sum_pi_single_apply]
    exact CharTwo.add_self_eq_zero 1
  rw [hp, hsq, mul_zero, add_zero]

/-- Coordinate-permutation representation on `(Fin N → ZMod 2, geomOrthF2Form N ε)`
(`main.tex:304`). -/
noncomputable def geomOrthF2PermHom (N : ℕ) (ε : ZMod 2) :
    Equiv.Perm (Fin N) →* orthogonalGroup (geomOrthF2Form N ε) where
  toFun τ := ⟨permCoordEquiv (ZMod 2) N τ,
    TauCeti.QuadraticMap.mem_orthogonalGroup_iff.mpr fun x ↦ by
      induction τ using Equiv.Perm.swap_induction_on generalizing x with
      | one => simp
      | swap_mul σ a b hab ih =>
        rw [permCoordEquiv_mul]
        change geomOrthF2Form N ε
          (permCoordEquiv (ZMod 2) N (Equiv.swap a b) (permCoordEquiv (ZMod 2) N σ x)) = _
        set z := permCoordEquiv (ZMod 2) N σ x
        have hsw : permCoordEquiv (ZMod 2) N (Equiv.swap a b) z =
            z + (z a + z b) • (Pi.single a 1 + Pi.single b 1) := by
          ext k; simp only [permCoordEquiv_apply, Equiv.swap_inv, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul]
          by_cases hka : k = a
          · subst k; simp only [Equiv.swap_apply_left, Pi.single_apply, ↓reduceIte,
              ite_eq_right hab, add_zero, mul_one]
            rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
          · by_cases hkb : k = b
            · subst k; simp only [Equiv.swap_apply_right, Pi.single_apply,
                ite_eq_right hab.symm, ↓reduceIte, zero_add, mul_one]
              rw [add_comm (z a) (z b), ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
            · simp [Equiv.swap_apply_of_ne_of_ne hka hkb, hka, hkb]
        rw [hsw, QuadraticMap.map_add (geomOrthF2Form N ε),
          QuadraticMap.map_smul (geomOrthF2Form N ε), ← polarBilin_apply_apply,
          LinearMap.map_smul, smul_eq_mul, smul_eq_mul, geomOrthF2Form_pair_ne ε hab, mul_one,
          polarBilin_geomOrthF2Form]
        have hsum_ab : (∑ i : Fin N, ((Pi.single a 1 + Pi.single b 1 : Fin N → ZMod 2) i)) = 0 := by
          rw [Pi.add_def, Finset.sum_add_distrib, sum_pi_single_apply, sum_pi_single_apply]
          exact CharTwo.add_self_eq_zero 1
        have hdot : (∑ i : Fin N,
            z i * ((Pi.single a 1 + Pi.single b 1 : Fin N → ZMod 2) i)) = z a + z b := by
          simp_rw [Pi.add_apply, mul_add, Finset.sum_add_distrib]
          congr 1 <;> [rw [Finset.sum_eq_single a]; rw [Finset.sum_eq_single b]] <;>
            simp (config := { contextual := true })
        rw [hsum_ab, mul_zero, zero_add, hdot, zmod2_mul_self_geom, add_assoc,
          CharTwo.add_self_eq_zero, add_zero, ih]⟩
  map_one' := Subtype.ext (permCoordEquiv_one (ZMod 2) N)
  map_mul' a b := Subtype.ext (permCoordEquiv_mul (ZMod 2) N a b)

lemma geomOrthF2PermHom_isSwap_mem (N : ℕ) (ε : ZMod 2) {τ : Equiv.Perm (Fin N)} (hτ : τ.IsSwap) :
    geomOrthF2PermHom N ε τ ∈ orthTransvectionSetF2 (geomOrthF2Form N ε) := by
  rcases hτ with ⟨i, j, hij, rfl⟩
  refine ⟨Pi.single i 1 + Pi.single j 1, geomOrthF2Form_pair_ne ε hij,
    Subtype.ext (LinearEquiv.ext fun x ↦ funext fun k ↦ ?_)⟩
  have hval := congrFun
    (orthTransvectionF2_apply (geomOrthF2Form N ε) (Pi.single i 1 + Pi.single j 1)
      (geomOrthF2Form_pair_ne ε hij) x) k
  rw [hval, polarBilin_geomOrthF2Form]
  have hsum : (∑ r : Fin N, ((Pi.single i 1 + Pi.single j 1 : Fin N → ZMod 2) r)) = 0 := by
    rw [Pi.add_def, Finset.sum_add_distrib, sum_pi_single_apply, sum_pi_single_apply]
    exact CharTwo.add_self_eq_zero 1
  have hdot : (∑ r : Fin N,
      ((Pi.single i 1 + Pi.single j 1 : Fin N → ZMod 2) r) * x r) = x i + x j := by
    simp_rw [Pi.add_apply, add_mul, Finset.sum_add_distrib]
    congr 1 <;> [rw [Finset.sum_eq_single i]; rw [Finset.sum_eq_single j]] <;>
      simp (config := { contextual := true })
  rw [hsum, zero_mul, zero_add, hdot]
  simp only [geomOrthF2PermHom, MonoidHom.coe_mk, OneHom.coe_mk, permCoordEquiv_apply,
    Equiv.swap_inv, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hki : k = i
  · subst k; simp only [Equiv.swap_apply_left, Pi.single_apply, ↓reduceIte, ite_eq_right hij,
      add_zero, mul_one]
    rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  · by_cases hkj : k = j
    · subst k; simp only [Equiv.swap_apply_right, Pi.single_apply, ite_eq_right hij.symm,
        ↓reduceIte, zero_add, mul_one]
      rw [add_comm (x i) (x j), ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    · simp [Equiv.swap_apply_of_ne_of_ne hki hkj, hki, hkj]

private lemma equivalent_geomOrthF2Form_four (δ : ZMod 2) :
    (geomOrthF2Form 4 δ).Equivalent (QuadraticForm.stdMinusZMod2 1) := by
  let b0 := Pi.basisFun (ZMod 2) (Fin 4)
  rcases zmod2_cases δ with rfl | rfl
  · let vecs : Fin 4 → (Fin 4 → ZMod 2) :=
      ![![1, 1, 0, 0], ![0, 1, 1, 0], ![1, 1, 1, 1], ![0, 0, 0, 1]]
    have hli : LinearIndependent (ZMod 2) vecs := by
      rw [Fintype.linearIndependent_iff]; intro c hc
      have h0123 : c 0 • vecs 0 + c 1 • vecs 1 + c 2 • vecs 2 + c 3 • vecs 3 = 0 := by
        simpa [Fin.sum_univ_four, add_assoc] using hc
      rcases zmod2_cases (c 0) with h0 | h0 <;> rcases zmod2_cases (c 1) with h1 | h1 <;>
        rcases zmod2_cases (c 2) with h2 | h2 <;> rcases zmod2_cases (c 3) with h3 | h3
      · intro i; fin_cases i <;> assumption
      all_goals exfalso; rw [h0, h1, h2, h3] at h0123; revert h0123; decide
    have : Nonempty (Fin 4) := ⟨0⟩
    let bNew := basisOfLinearIndependentOfCardEqFinrank hli (by simp)
    have hbNew : ∀ j : Fin 4, bNew j = vecs j :=
      fun j ↦ congrFun (coe_basisOfLinearIndependentOfCardEqFinrank _ _) j
    refine equivalent_of_basis_eq bNew b0 (fun i ↦ ?_) (fun i j hij ↦ ?_)
    · rw [hbNew i]; simp only [b0, Pi.basisFun_apply]; fin_cases i <;> decide
    · rw [hbNew i, hbNew j]; simp only [b0, Pi.basisFun_apply]
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide
  · let vecs : Fin 4 → (Fin 4 → ZMod 2) :=
      ![![1, 0, 0, 0], ![0, 1, 0, 0], ![1, 1, 1, 0], ![1, 1, 0, 1]]
    have hli : LinearIndependent (ZMod 2) vecs := by
      rw [Fintype.linearIndependent_iff]; intro c hc
      have h0123 : c 0 • vecs 0 + c 1 • vecs 1 + c 2 • vecs 2 + c 3 • vecs 3 = 0 := by
        simpa [Fin.sum_univ_four, add_assoc] using hc
      rcases zmod2_cases (c 0) with h0 | h0 <;> rcases zmod2_cases (c 1) with h1 | h1 <;>
        rcases zmod2_cases (c 2) with h2 | h2 <;> rcases zmod2_cases (c 3) with h3 | h3
      · intro i; fin_cases i <;> assumption
      all_goals exfalso; rw [h0, h1, h2, h3] at h0123; revert h0123; decide
    have : Nonempty (Fin 4) := ⟨0⟩
    let bNew := basisOfLinearIndependentOfCardEqFinrank hli (by simp)
    have hbNew : ∀ j : Fin 4, bNew j = vecs j :=
      fun j ↦ congrFun (coe_basisOfLinearIndependentOfCardEqFinrank _ _) j
    refine equivalent_of_basis_eq bNew b0 (fun i ↦ ?_) (fun i j hij ↦ ?_)
    · rw [hbNew i]; simp only [b0, Pi.basisFun_apply]; fin_cases i <;> decide
    · rw [hbNew i, hbNew j]; simp only [b0, Pi.basisFun_apply]
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide

private lemma equivalent_geomOrthF2Form_step_general {N : ℕ}
    (hcastN : ((N : ℕ) : ZMod 2) = 0)
    (honesN : permSymmetricForm N (onesVecF2 N) = 1) (ε : ZMod 2) :
    (geomOrthF2Form (N + 4) ε).Equivalent
      ((geomOrthF2Form N ε).prod (geomOrthF2Form 4 (ε + 1))) := by
  let padL (x : Fin N → ZMod 2) : Fin (N + 4) → ZMod 2 :=
    fun k ↦ if hk : k.1 < N then x ⟨k.1, hk⟩ else 0
  let padR (z : Fin 4 → ZMod 2) : Fin (N + 4) → ZMod 2 :=
    fun k ↦ if hk : k.1 < N then 0 else z ⟨k.1 - N, by omega⟩
  have hsumL (x : Fin N → ZMod 2) : ∑ k : Fin (N + 4), padL x k = ∑ i : Fin N, x i := by
    rw [Fin.sum_univ_add]
    have h2 : (∑ l : Fin 4, padL x (Fin.natAdd N l)) = 0 :=
      Finset.sum_eq_zero fun l _ ↦ by simp [padL]
    rw [h2, add_zero]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [padL, i.2]
  have hsumR (z : Fin 4 → ZMod 2) : ∑ k : Fin (N + 4), padR z k = ∑ l : Fin 4, z l := by
    rw [Fin.sum_univ_add]
    have h1 : (∑ i : Fin N, padR z (Fin.castAdd 4 i)) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [padR, i.2]
    rw [h1, zero_add]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    dsimp only [padR, Fin.val_natAdd]
    rw [dite_eq_right (fun h ↦ absurd h (by omega))]
    exact congrArg z (Fin.ext (by dsimp only; omega))
  have hQL (x : Fin N → ZMod 2) : geomOrthF2Form (N + 4) ε (padL x) = geomOrthF2Form N ε x := by
    rw [geomOrthF2Form_apply, geomOrthF2Form_apply, permSymmetricForm_apply,
      permSymmetricForm_apply, Fin.sum_univ_add, Fin.sum_univ_add]
    have hsq2 : (∑ l : Fin 4, padL x (Fin.natAdd N l) * padL x (Fin.natAdd N l)) = 0 :=
      Finset.sum_eq_zero fun l _ ↦ by simp [padL]
    have hsq1 : (∑ i : Fin N, padL x (Fin.castAdd 4 i) * padL x (Fin.castAdd 4 i)) =
        ∑ i : Fin N, x i * x i :=
      Finset.sum_congr rfl fun i _ ↦ by simp [padL, i.2]
    have hsym2 : (∑ l : Fin 4, ∑ j : Fin (N + 4),
        if (Fin.natAdd N l).1 < j.1 then padL x (Fin.natAdd N l) * padL x j else 0) = 0 :=
      Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun j _ ↦ by simp [padL]
    have hsym1 : (∑ i : Fin N, ∑ j : Fin (N + 4),
        if (Fin.castAdd 4 i).1 < j.1 then padL x (Fin.castAdd 4 i) * padL x j else 0) =
        ∑ i : Fin N, ∑ j : Fin N, if i.1 < j.1 then x i * x j else 0 :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [Fin.sum_univ_add]
        have hr : (∑ l : Fin 4,
            if (Fin.castAdd 4 i).1 < (Fin.natAdd N l).1 then
              padL x (Fin.castAdd 4 i) * padL x (Fin.natAdd N l) else 0) = 0 :=
          Finset.sum_eq_zero fun l _ ↦ by simp [padL]
        rw [hr, add_zero]
        exact Finset.sum_congr rfl fun j _ ↦ by simp [padL, i.2, j.2]
    rw [hsym2, add_zero, hsym1, hsq2, add_zero, hsq1]
  have hQR (z : Fin 4 → ZMod 2) : geomOrthF2Form (N + 4) ε (padR z) = geomOrthF2Form 4 ε z := by
    rw [geomOrthF2Form_apply, geomOrthF2Form_apply, permSymmetricForm_apply,
      permSymmetricForm_apply, Fin.sum_univ_add, Fin.sum_univ_add]
    have hsq1 : (∑ i : Fin N, padR z (Fin.castAdd 4 i) * padR z (Fin.castAdd 4 i)) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [padR, i.2]
    have hsq2 : (∑ l : Fin 4, padR z (Fin.natAdd N l) * padR z (Fin.natAdd N l)) =
        ∑ l : Fin 4, z l * z l :=
      Finset.sum_congr rfl fun l _ ↦ by
        dsimp only [padR, Fin.val_natAdd]
        rw [dite_eq_right (fun h ↦ absurd h (by omega))]
        have hl : (⟨N + l.1 - N, by omega⟩ : Fin 4) = l := Fin.ext (by dsimp only; omega)
        rw [hl]
    have hsym1 : (∑ i : Fin N, ∑ j : Fin (N + 4),
        if (Fin.castAdd 4 i).1 < j.1 then padR z (Fin.castAdd 4 i) * padR z j else 0) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by simp [padR, i.2]
    have hsym2 : (∑ l : Fin 4, ∑ j : Fin (N + 4),
        if (Fin.natAdd N l).1 < j.1 then padR z (Fin.natAdd N l) * padR z j else 0) =
        ∑ l : Fin 4, ∑ m : Fin 4, if l.1 < m.1 then z l * z m else 0 :=
      Finset.sum_congr rfl fun l _ ↦ by
        rw [Fin.sum_univ_add]
        have hl1 : (∑ i : Fin N,
            if (Fin.natAdd N l).1 < (Fin.castAdd 4 i).1 then
              padR z (Fin.natAdd N l) * padR z (Fin.castAdd 4 i) else 0) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by simp [padR, i.2]
        rw [hl1, zero_add]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        dsimp only [padR, Fin.val_natAdd]
        rw [dite_eq_right (fun h ↦ absurd h (by omega)),
          dite_eq_right (fun h ↦ absurd h (by omega))]
        have hl' : (⟨N + l.1 - N, by omega⟩ : Fin 4) = l := Fin.ext (by dsimp only; omega)
        have hm' : (⟨N + m.1 - N, by omega⟩ : Fin 4) = m := Fin.ext (by dsimp only; omega)
        rw [hl', hm']; split_ifs <;> first | rfl | omega
    rw [hsym1, zero_add, hsym2, hsq1, zero_add, hsq2]
  let e : ((Fin N → ZMod 2) × (Fin 4 → ZMod 2)) ≃ₗ[ZMod 2] (Fin (N + 4) → ZMod 2) :=
    { toFun := fun p ↦
        padL p.1 + ((∑ l : Fin 4, p.2 l) • padL (onesVecF2 N) + padR p.2)
      invFun := fun w ↦
        (fun i ↦ w ⟨i.1, by omega⟩ + ∑ l : Fin 4, w ⟨N + l.1, by omega⟩,
         fun l ↦ w ⟨N + l.1, by omega⟩)
      left_inv := fun p ↦ Prod.ext
        (funext fun i ↦ by
          have hr : (fun l : Fin 4 ↦ (padL p.1 + ((∑ m : Fin 4, p.2 m) • padL (onesVecF2 N) +
              padR p.2)) ⟨N + l.1, by omega⟩) = p.2 := by
            ext l; simp only [Pi.add_apply, Pi.smul_apply, padL, padR,
              show ¬ (N + l.1 < N) by omega, ↓reduceDIte, smul_zero, zero_add]
            exact congrArg p.2 (Fin.ext (by dsimp only; omega))
          change (padL p.1 + ((∑ m : Fin 4, p.2 m) • padL (onesVecF2 N) + padR p.2))
              ⟨i.1, by omega⟩ +
            ∑ l : Fin 4, (padL p.1 + ((∑ m : Fin 4, p.2 m) • padL (onesVecF2 N) +
              padR p.2)) ⟨N + l.1, by omega⟩ = p.1 i
          rw [Finset.sum_congr rfl fun l _ ↦ congrFun hr l]
          simp only [Pi.add_apply, Pi.smul_apply, padL, padR, i.2, ↓reduceDIte, onesVecF2_apply,
            smul_eq_mul, mul_one, add_zero]
          rw [add_assoc, CharTwo.add_self_eq_zero, add_zero])
        (funext fun l ↦ by
          simp only [Pi.add_apply, Pi.smul_apply, padL, padR,
            show ¬ (N + l.1 < N) by omega, ↓reduceDIte, smul_zero, zero_add]
          exact congrArg p.2 (Fin.ext (by dsimp only; omega)))
      right_inv := fun w ↦ funext fun k ↦ by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hk : k.1 < N
        · simp only [padL, padR, hk, ↓reduceDIte, onesVecF2_apply, mul_one, add_zero]
          rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
        · simp only [padL, padR, hk, ↓reduceDIte, mul_zero, zero_add]
          exact congrArg w (Fin.ext (by dsimp only; omega))
      map_add' := fun p q ↦ funext fun k ↦ by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Finset.sum_add_distrib, padL, padR]
        split_ifs <;> ring
      map_smul' := fun c p ↦ funext fun k ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, ← Finset.mul_sum, padL, padR]
        split_ifs <;> ring }
  refine ⟨({ toLinearEquiv := e, map_app' := fun p ↦ ?_ } :
    ((geomOrthF2Form N ε).prod (geomOrthF2Form 4 (ε + 1))).IsometryEquiv
      (geomOrthF2Form (N + 4) ε)).symm⟩
  set s := ∑ l : Fin 4, p.2 l
  change geomOrthF2Form (N + 4) ε (padL p.1 + (s • padL (onesVecF2 N) + padR p.2)) =
    geomOrthF2Form N ε p.1 + geomOrthF2Form 4 (ε + 1) p.2
  have hsum_onesL : ∑ k : Fin (N + 4), padL (onesVecF2 N) k = 0 := by
    rw [hsumL]; simp [onesVecF2_apply, hcastN]
  have horth1 : (geomOrthF2Form (N + 4) ε).polarBilin (padL p.1)
      (s • padL (onesVecF2 N) + padR p.2) = 0 := by
    rw [polarBilin_geomOrthF2Form, hsumL]
    have hsum_v : ∑ j : Fin (N + 4), (s • padL (onesVecF2 N) + padR p.2) j = s := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hsum_onesL, mul_zero, zero_add, hsumR]
      rfl
    have hdot_v : ∑ k : Fin (N + 4), padL p.1 k * (s • padL (onesVecF2 N) + padR p.2) k =
        (∑ i : Fin N, p.1 i) * s := by
      rw [Fin.sum_univ_add]
      have hd2 : (∑ l : Fin 4, padL p.1 (Fin.natAdd N l) *
          (s • padL (onesVecF2 N) + padR p.2) (Fin.natAdd N l)) = 0 :=
        Finset.sum_eq_zero fun l _ ↦ by simp [padL]
      rw [hd2, add_zero, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by
        simp [padL, padR, i.2, onesVecF2_apply, mul_comm]
    rw [hsum_v, hdot_v]; exact CharTwo.add_self_eq_zero _
  have horth2 : (geomOrthF2Form (N + 4) ε).polarBilin (s • padL (onesVecF2 N)) (padR p.2) = 0 := by
    rw [LinearMap.map_smul₂, polarBilin_geomOrthF2Form, hsum_onesL, zero_mul, zero_add]
    have hdisj : (∑ k : Fin (N + 4), padL (onesVecF2 N) k * padR p.2 k) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by by_cases hk : k.1 < N <;> simp [padL, padR, hk]
    rw [hdisj, smul_zero]
  have hQones : geomOrthF2Form (N + 4) ε (padL (onesVecF2 N)) = 1 := by
    rw [hQL, geomOrthF2Form_apply, honesN]
    have hsq1 : (∑ i : Fin N, onesVecF2 N i * onesVecF2 N i) = 0 := by
      simp [onesVecF2_apply, hcastN]
    rw [hsq1, mul_zero, add_zero]
  rw [QuadraticMap.map_add (geomOrthF2Form (N + 4) ε), ← polarBilin_apply_apply, horth1,
    add_zero, hQL, QuadraticMap.map_add (geomOrthF2Form (N + 4) ε), ← polarBilin_apply_apply,
    horth2, add_zero, QuadraticMap.map_smul (geomOrthF2Form (N + 4) ε), hQones, smul_eq_mul,
    mul_one, zmod2_mul_self_geom, hQR, geomOrthF2Form_apply, geomOrthF2Form_apply,
    geomOrthF2Form_apply]
  have hs_eq : s = ∑ l : Fin 4, p.2 l * p.2 l := by
    dsimp only [s]; exact Finset.sum_congr rfl fun l _ ↦ (zmod2_mul_self_geom (p.2 l)).symm
  rw [hs_eq]; ring

/-- Orthogonal `+`/`-` classification of `geomOrthF2Form (4 * t + 2) ε` (`main.tex:304`). -/
theorem equivalent_geomOrthF2Form_two_mod_four (t : ℕ) :
    (geomOrthF2Form (4 * t + 2) (if t % 2 = 0 then 0 else 1)).Equivalent
      (QuadraticForm.stdPlusZMod2 (2 * t + 1)) ∧
    (geomOrthF2Form (4 * t + 2) (if t % 2 = 0 then 1 else 0)).Equivalent
      (QuadraticForm.stdMinusZMod2 (2 * t)) := by
  induction t with
  | zero =>
    simp only [Nat.zero_mod, ↓reduceIte, Nat.mul_zero]
    refine ⟨⟨{ toLinearEquiv := LinearEquiv.refl (ZMod 2) (Fin 2 → ZMod 2)
               map_app' := fun x ↦ by
                 change QuadraticForm.stdPlusZMod2 1 x = geomOrthF2Form 2 0 x
                 rcases zmod2_cases (x 0) with h0 | h0 <;> rcases zmod2_cases (x 1) with h1 | h1 <;>
                   (have hx : x = ![x 0, x 1] := funext fun i ↦ by fin_cases i <;> rfl
                    rw [hx, h0, h1]; decide) }⟩,
            ⟨{ toLinearEquiv := LinearEquiv.refl (ZMod 2) (Fin 2 → ZMod 2)
               map_app' := fun x ↦ by
                 change QuadraticForm.stdMinusZMod2 0 x = geomOrthF2Form 2 1 x
                 rcases zmod2_cases (x 0) with h0 | h0 <;> rcases zmod2_cases (x 1) with h1 | h1 <;>
                   (have hx : x = ![x 0, x 1] := funext fun i ↦ by fin_cases i <;> rfl
                    rw [hx, h0, h1]; decide) }⟩⟩
  | succ t ih =>
    obtain ⟨ihPlus, ihMinus⟩ := ih
    have hcast : ((4 * t + 2 : ℕ) : ZMod 2) = 0 := by
      push_cast; linear_combination (2 * (t : ZMod 2) + 1) * zmod2_zero_geom
    have h4step (ε : ZMod 2) : (geomOrthF2Form (4 * (t + 1) + 2) ε).Equivalent
        ((geomOrthF2Form (4 * t + 2) ε).prod (QuadraticForm.stdMinusZMod2 1)) := by
      rw [show 4 * (t + 1) + 2 = (4 * t + 2) + 4 by omega]
      exact (equivalent_geomOrthF2Form_step_general hcast
        (permSymmetricForm_ones_two_mod_four t) ε).trans
          ((QuadraticMap.Equivalent.refl _).prod (equivalent_geomOrthF2Form_four (ε + 1)))
    have hPlusMinus : ∀ k : ℕ,
        ((QuadraticForm.stdPlusZMod2 k).prod (QuadraticForm.stdMinusZMod2 1)).Equivalent
          (QuadraticForm.stdMinusZMod2 (k + 1)) := fun k ↦
      (equivOfIso (IsometryEquiv.prodComm _ _)).trans
        (equivalent_stdMinus_prod_stdPlus.trans (by rw [Nat.add_comm 1 k]))
    have hMinusMinus : ∀ k : ℕ,
        ((QuadraticForm.stdMinusZMod2 k).prod (QuadraticForm.stdMinusZMod2 1)).Equivalent
          (QuadraticForm.stdPlusZMod2 (k + 3)) := fun k ↦ by
      have h1 : ((QuadraticForm.stdMinusZMod2 k).prod (QuadraticForm.stdMinusZMod2 1)).Equivalent
          (((QuadraticForm.stdMinusZMod2 0).prod (QuadraticForm.stdPlusZMod2 k)).prod
            ((QuadraticForm.stdMinusZMod2 0).prod (QuadraticForm.stdPlusZMod2 1))) :=
        (equivOfIso (isometryEquivStdMinusProd k)).prod (equivOfIso (isometryEquivStdMinusProd 1))
      have h2 : (((QuadraticForm.stdMinusZMod2 0).prod (QuadraticForm.stdPlusZMod2 k)).prod
            ((QuadraticForm.stdMinusZMod2 0).prod (QuadraticForm.stdPlusZMod2 1))).Equivalent
          ((QuadraticForm.stdMinusZMod2 0).prod
            ((QuadraticForm.stdPlusZMod2 k).prod
              ((QuadraticForm.stdMinusZMod2 0).prod (QuadraticForm.stdPlusZMod2 1)))) :=
        ⟨IsometryEquiv.prodAssoc _ _ _⟩
      have hmid : ((QuadraticForm.stdPlusZMod2 k).prod
            ((QuadraticForm.stdMinusZMod2 0).prod (QuadraticForm.stdPlusZMod2 1))).Equivalent
          ((QuadraticForm.stdMinusZMod2 0).prod
            ((QuadraticForm.stdPlusZMod2 k).prod (QuadraticForm.stdPlusZMod2 1))) :=
        QuadraticMap.Equivalent.trans ⟨(IsometryEquiv.prodAssoc _ _ _).symm⟩
          (((equivOfIso (IsometryEquiv.prodComm _ _)).prod (QuadraticMap.Equivalent.refl _)).trans
            ⟨IsometryEquiv.prodAssoc (QuadraticForm.stdMinusZMod2 0)
              (QuadraticForm.stdPlusZMod2 k) (QuadraticForm.stdPlusZMod2 1)⟩)
      have h3 : ((QuadraticForm.stdMinusZMod2 0).prod
            ((QuadraticForm.stdMinusZMod2 0).prod
              ((QuadraticForm.stdPlusZMod2 k).prod (QuadraticForm.stdPlusZMod2 1)))).Equivalent
          (((QuadraticForm.stdMinusZMod2 0).prod (QuadraticForm.stdMinusZMod2 0)).prod
            ((QuadraticForm.stdPlusZMod2 k).prod (QuadraticForm.stdPlusZMod2 1))) :=
        ⟨(IsometryEquiv.prodAssoc _ _ _).symm⟩
      exact h1.trans (h2.trans (((QuadraticMap.Equivalent.refl _).prod hmid).trans
        (h3.trans ((QuadraticForm.equivalent_stdMinusZero_prod_self.prod
          (equivalent_stdPlus_prod_stdPlus (a := k) (b := 1))).trans
            (equivalent_stdPlus_prod_stdPlus (a := 2) (b := k + 1) |>.trans
              (by rw [show 2 + (k + 1) = k + 3 by omega]))))))
    by_cases hev : t % 2 = 0
    · simp only [hev, ↓reduceIte, show ¬ ((t + 1) % 2 = 0) by omega] at ihPlus ihMinus ⊢
      exact ⟨(h4step 1).trans ((ihMinus.prod (QuadraticMap.Equivalent.refl _)).trans
          (hMinusMinus (2 * t))),
        (h4step 0).trans ((ihPlus.prod (QuadraticMap.Equivalent.refl _)).trans
          (hPlusMinus (2 * t + 1)))⟩
    · simp only [hev, ↓reduceIte, show (t + 1) % 2 = 0 by omega] at ihPlus ihMinus ⊢
      exact ⟨(h4step 0).trans ((ihMinus.prod (QuadraticMap.Equivalent.refl _)).trans
          (hMinusMinus (2 * t))),
        (h4step 1).trans ((ihPlus.prod (QuadraticMap.Equivalent.refl _)).trans
          (hPlusMinus (2 * t + 1)))⟩

/-- **Subsection 5.4 (`n = 4 * t + 2`, `+` type, `main.tex:304`)**:
swap-preserving embedding of `S_{4t+2}` into $O_{4t+2}^+(2)$. -/
noncomputable def geomOrthF2TwoModFourPlusEmbed (t : ℕ) :
    Equiv.Perm (Fin (4 * t + 2)) →* orthogonalGroup (QuadraticForm.stdPlusZMod2 (2 * t + 1)) :=
  transportPermOrthF2 (Classical.choice (equivalent_geomOrthF2Form_two_mod_four t).1)
    (geomOrthF2PermHom (4 * t + 2) (if t % 2 = 0 then 0 else 1))

theorem geomOrthF2TwoModFourPlusEmbed_isSwap_mem (t : ℕ) {τ : Equiv.Perm (Fin (4 * t + 2))}
    (hτ : τ.IsSwap) :
    geomOrthF2TwoModFourPlusEmbed t τ ∈
      orthTransvectionSetF2 (QuadraticForm.stdPlusZMod2 (2 * t + 1)) := by
  dsimp only [geomOrthF2TwoModFourPlusEmbed]
  exact transportPermOrthF2_isSwap_mem (fun h ↦ geomOrthF2PermHom_isSwap_mem _ _ h) hτ

theorem geomOrthF2TwoModFourPlusEmbed_injective {t : ℕ} (ht : 1 ≤ t) :
    Function.Injective (geomOrthF2TwoModFourPlusEmbed t) := by
  refine injective_of_perm_five_le_swap_ne (by omega) _ ?_
  dsimp only [geomOrthF2TwoModFourPlusEmbed]
  refine transportPermOrthF2_swap_ne (by omega) fun heq ↦ ?_
  let i₀ : Fin (4 * t + 2) := ⟨0, by omega⟩
  let i₁ : Fin (4 * t + 2) := ⟨1, by omega⟩
  let i₂ : Fin (4 * t + 2) := ⟨2, by omega⟩
  have h10 : i₁ ≠ i₀ := Fin.ne_of_val_ne (by dsimp only [i₁, i₀]; omega)
  have h12 : i₁ ≠ i₂ := Fin.ne_of_val_ne (by dsimp only [i₁, i₂]; omega)
  have happ := congrArg (fun g : orthogonalGroup _ ↦ g.1 (Pi.single i₀ 1) i₁) heq
  simp only [geomOrthF2PermHom, MonoidHom.coe_mk, OneHom.coe_mk, permCoordEquiv_apply,
    Equiv.swap_inv] at happ
  rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h10 h12] at happ
  simp only [Pi.single_apply, h10, ↓reduceIte] at happ
  exact one_ne_zero happ

/-- **Subsection 5.4 (`n = 4 * t + 2`, `-` type, `main.tex:304`)**:
swap-preserving embedding of `S_{4t+2}` into $O_{4t+2}^-(2)$. -/
noncomputable def geomOrthF2TwoModFourMinusEmbed (t : ℕ) :
    Equiv.Perm (Fin (4 * t + 2)) →* orthogonalGroup (QuadraticForm.stdMinusZMod2 (2 * t)) :=
  transportPermOrthF2 (Classical.choice (equivalent_geomOrthF2Form_two_mod_four t).2)
    (geomOrthF2PermHom (4 * t + 2) (if t % 2 = 0 then 1 else 0))

theorem geomOrthF2TwoModFourMinusEmbed_isSwap_mem (t : ℕ) {τ : Equiv.Perm (Fin (4 * t + 2))}
    (hτ : τ.IsSwap) :
    geomOrthF2TwoModFourMinusEmbed t τ ∈
      orthTransvectionSetF2 (QuadraticForm.stdMinusZMod2 (2 * t)) := by
  dsimp only [geomOrthF2TwoModFourMinusEmbed]
  exact transportPermOrthF2_isSwap_mem (fun h ↦ geomOrthF2PermHom_isSwap_mem _ _ h) hτ

theorem geomOrthF2TwoModFourMinusEmbed_injective {t : ℕ} (ht : 1 ≤ t) :
    Function.Injective (geomOrthF2TwoModFourMinusEmbed t) := by
  refine injective_of_perm_five_le_swap_ne (by omega) _ ?_
  dsimp only [geomOrthF2TwoModFourMinusEmbed]
  refine transportPermOrthF2_swap_ne (by omega) fun heq ↦ ?_
  let i₀ : Fin (4 * t + 2) := ⟨0, by omega⟩
  let i₁ : Fin (4 * t + 2) := ⟨1, by omega⟩
  let i₂ : Fin (4 * t + 2) := ⟨2, by omega⟩
  have h10 : i₁ ≠ i₀ := Fin.ne_of_val_ne (by dsimp only [i₁, i₀]; omega)
  have h12 : i₁ ≠ i₂ := Fin.ne_of_val_ne (by dsimp only [i₁, i₂]; omega)
  have happ := congrArg (fun g : orthogonalGroup _ ↦ g.1 (Pi.single i₀ 1) i₁) heq
  simp only [geomOrthF2PermHom, MonoidHom.coe_mk, OneHom.coe_mk, permCoordEquiv_apply,
    Equiv.swap_inv] at happ
  rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h10 h12] at happ
  simp only [Pi.single_apply, h10, ↓reduceIte] at happ
  exact one_ne_zero happ

/-! ### 3. Subsection 5.4 (`main.tex:305`) counterexample and repaired odd-`n` embeddings -/

/-- **`main.tex:305` boundary counterexample (`n = 5`, `ε = +`)**: no injective swap-preserving
homomorphism `Equiv.Perm (Fin 5) →* O_4^+(2)` exists because $\varphi(O_4^+(2)) = 3$. -/
theorem not_exists_symEmbed_five_orthPlusF2_four :
    ¬ ∃ ψ : Equiv.Perm (Fin 5) →* orthogonalGroup (QuadraticForm.stdPlusZMod2 2),
      Function.Injective ψ ∧ ∀ τ : Equiv.Perm (Fin 5), τ.IsSwap →
        ψ τ ∈ orthTransvectionSetF2 (QuadraticForm.stdPlusZMod2 2) := by
  rintro ⟨ψ, hinj, hsw⟩
  have hfin : Finite (orthogonalGroup (QuadraticForm.stdPlusZMod2 2)) :=
    Finite.of_injective (fun g ↦ (g.1 : (Fin 4 → ZMod 2) → (Fin 4 → ZMod 2)))
      (fun _ _ h ↦ Subtype.ext (DFunLike.coe_injective h))
  let _ : Fintype (orthogonalGroup (QuadraticForm.stdPlusZMod2 2)) := Fintype.ofFinite _
  have hbdd : BddAbove {n : ℕ | ∃ φ : Equiv.Perm (Fin n) →*
      orthogonalGroup (QuadraticForm.stdPlusZMod2 2), Function.Injective φ ∧
      ∀ τ : Equiv.Perm (Fin n), τ.IsSwap →
        φ τ ∈ orthTransvectionSetF2 (QuadraticForm.stdPlusZMod2 2)} := by
    refine ⟨Fintype.card (orthogonalGroup (QuadraticForm.stdPlusZMod2 2)),
      fun n ⟨φ, hφinj, _⟩ ↦ ?_⟩
    have hcard := Fintype.card_le_of_injective φ hφinj
    rw [Fintype.card_perm, Fintype.card_fin] at hcard
    exact le_trans (Nat.self_le_factorial n) hcard
  have hle : 5 ≤ PaperLib.Group.symEmbedBound (orthogonalGroup (QuadraticForm.stdPlusZMod2 2))
      (orthTransvectionSetF2 (QuadraticForm.stdPlusZMod2 2)) := by
    rw [PaperLib.Group.symEmbedBound_def]
    exact le_csSup hbdd ⟨ψ, hinj, hsw⟩
  have h3 : PaperLib.Group.symEmbedBound (orthogonalGroup (QuadraticForm.stdPlusZMod2 2))
      (orthTransvectionSetF2 (QuadraticForm.stdPlusZMod2 2)) = 3 :=
    symEmbedBound_orthPlusF2_four
  omega

/-- Coordinate-permutation representation on `(permEvenSubspace N, permEvenForm N)`. -/
noncomputable def permEvenF2PermHom (N : ℕ) :
    Equiv.Perm (Fin N) →* orthogonalGroup (permEvenForm N) where
  toFun τ :=
    ⟨{ toFun := fun x ↦ ⟨permCoordEquiv (ZMod 2) N τ x.1, by
          rw [mem_permEvenSubspace_iff, sum_permCoordEquiv]
          exact (mem_permEvenSubspace_iff x.1).mp x.2⟩
       invFun := fun x ↦ ⟨permCoordEquiv (ZMod 2) N τ⁻¹ x.1, by
          rw [mem_permEvenSubspace_iff, sum_permCoordEquiv]
          exact (mem_permEvenSubspace_iff x.1).mp x.2⟩
       left_inv := fun x ↦ Subtype.ext (funext fun i ↦ by simp)
       right_inv := fun x ↦ Subtype.ext (funext fun i ↦ by simp)
       map_add' := fun _ _ ↦ Subtype.ext rfl
       map_smul' := fun _ _ ↦ Subtype.ext rfl },
     TauCeti.QuadraticMap.mem_orthogonalGroup_iff.mpr fun x ↦ by
       have h := TauCeti.QuadraticMap.map_app_of_mem_orthogonalGroup
         (geomOrthF2PermHom N 0 τ).2 x.1
       simp only [geomOrthF2Form_apply, zero_mul, add_zero] at h
       exact h⟩
  map_one' := Subtype.ext (LinearEquiv.ext fun x ↦ Subtype.ext (funext fun i ↦ by simp))
  map_mul' _ _ := Subtype.ext (LinearEquiv.ext fun x ↦ Subtype.ext (funext fun i ↦ by simp))

lemma permEvenF2PermHom_isSwap_mem (N : ℕ) {τ : Equiv.Perm (Fin N)} (hτ : τ.IsSwap) :
    permEvenF2PermHom N τ ∈ orthTransvectionSetF2 (permEvenForm N) := by
  rcases hτ with ⟨i, j, hij, rfl⟩
  have hv : permEvenForm N (pairEvenVecF2 i j hij) = 1 := permSymmetricForm_pairEvenVecF2 hij
  refine ⟨pairEvenVecF2 i j hij, hv,
    Subtype.ext (LinearEquiv.ext fun x ↦ Subtype.ext (funext fun k ↦ ?_))⟩
  have hval := congrArg (fun y : permEvenSubspace N ↦ y.1 k)
    (orthTransvectionF2_apply (permEvenForm N) (pairEvenVecF2 i j hij) hv x)
  rw [hval, polarBilin_permEvenForm]
  have hdot : (∑ r : Fin N, (pairEvenVecF2 i j hij).1 r * x.1 r) = x.1 i + x.1 j := by
    rw [pairEvenVecF2_coe]
    simp_rw [Pi.add_apply, add_mul, Finset.sum_add_distrib]
    congr 1 <;> [rw [Finset.sum_eq_single i]; rw [Finset.sum_eq_single j]] <;>
      simp (config := { contextual := true })
  rw [hdot]
  simp only [permEvenF2PermHom, MonoidHom.coe_mk, OneHom.coe_mk, LinearEquiv.coe_mk,
    LinearMap.coe_mk, AddHom.coe_mk, permCoordEquiv_apply, Equiv.swap_inv,
    Submodule.coe_add, Submodule.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    pairEvenVecF2_coe]
  by_cases hki : k = i
  · subst k; simp only [Equiv.swap_apply_left, Pi.single_apply, ↓reduceIte, ite_eq_right hij,
      add_zero, mul_one]
    rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  · by_cases hkj : k = j
    · subst k; simp only [Equiv.swap_apply_right, Pi.single_apply, ite_eq_right hij.symm,
        ↓reduceIte, zero_add, mul_one]
      rw [add_comm (x.1 i) (x.1 j), ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    · simp [Equiv.swap_apply_of_ne_of_ne hki hkj, hki, hkj]

/-- Isometry equivalence identifying `permEvenForm (2 * m + 1)` with `QuadraticForm.stdPlusZMod2 m`
when `m % 4 = 0 ∨ m % 4 = 3`. -/
noncomputable def geomOrthF2OddPlusIso (m : ℕ) (hm : 1 ≤ m) (hmod : m % 4 = 0 ∨ m % 4 = 3) :
    (permEvenForm (2 * m + 1)).IsometryEquiv (QuadraticForm.stdPlusZMod2 m) := by
  have h : (permEvenForm (2 * m + 1)).Equivalent (QuadraticForm.stdPlusZMod2 m) := by
    have h1 := equivalent_permEvenForm_odd m hm
    rwa [ite_eq_left hmod] at h1
  exact Classical.choice h

/-- **Repaired odd-`n` hyperplane embedding into $O_{n-1}^+(2)$ (`main.tex:305`)**:
for `n = 2 * m + 1` with `m ≥ 3` (`n ≥ 7`) and `m % 4 = 0 ∨ m % 4 = 3` (`n ≡ 1, 7 [MOD 8]`),
`S_{2m+1}` embeds faithfully and swap-preservingly into $O_{2m}^+(2)$. -/
noncomputable def geomOrthF2OddPlusEmbed (m : ℕ) (hm : 1 ≤ m) (hmod : m % 4 = 0 ∨ m % 4 = 3) :
    Equiv.Perm (Fin (2 * m + 1)) →* orthogonalGroup (QuadraticForm.stdPlusZMod2 m) :=
  transportPermOrthF2 (geomOrthF2OddPlusIso m hm hmod) (permEvenF2PermHom (2 * m + 1))

theorem geomOrthF2OddPlusEmbed_isSwap_mem (m : ℕ) (hm : 1 ≤ m) (hmod : m % 4 = 0 ∨ m % 4 = 3)
    {τ : Equiv.Perm (Fin (2 * m + 1))} (hτ : τ.IsSwap) :
    geomOrthF2OddPlusEmbed m hm hmod τ ∈ orthTransvectionSetF2 (QuadraticForm.stdPlusZMod2 m) := by
  dsimp only [geomOrthF2OddPlusEmbed]
  exact transportPermOrthF2_isSwap_mem (fun h ↦ permEvenF2PermHom_isSwap_mem _ h) hτ

theorem geomOrthF2OddPlusEmbed_injective {m : ℕ} (hm : 2 ≤ m) (hmod : m % 4 = 0 ∨ m % 4 = 3) :
    Function.Injective (geomOrthF2OddPlusEmbed m (by omega) hmod) := by
  refine injective_of_perm_five_le_swap_ne (by omega) _ ?_
  dsimp only [geomOrthF2OddPlusEmbed]
  refine transportPermOrthF2_swap_ne (by omega) fun heq ↦ ?_
  let i₀ : Fin (2 * m + 1) := ⟨0, by omega⟩
  let i₁ : Fin (2 * m + 1) := ⟨1, by omega⟩
  let i₂ : Fin (2 * m + 1) := ⟨2, by omega⟩
  let i₃ : Fin (2 * m + 1) := ⟨3, by omega⟩
  have h03 : i₀ ≠ i₃ := Fin.ne_of_val_ne (by dsimp only [i₀, i₃]; omega)
  have h10 : i₁ ≠ i₀ := Fin.ne_of_val_ne (by dsimp only [i₁, i₀]; omega)
  have h12 : i₁ ≠ i₂ := Fin.ne_of_val_ne (by dsimp only [i₁, i₂]; omega)
  have h13 : i₁ ≠ i₃ := Fin.ne_of_val_ne (by dsimp only [i₁, i₃]; omega)
  have happ := congrArg (fun g : orthogonalGroup _ ↦
    (g.1 (pairEvenVecF2 i₀ i₃ h03)).1 i₁) heq
  simp only [permEvenF2PermHom, MonoidHom.coe_mk, OneHom.coe_mk, LinearEquiv.coe_mk,
    LinearMap.coe_mk, AddHom.coe_mk, permCoordEquiv_apply, Equiv.swap_inv, pairEvenVecF2_coe,
    Pi.add_apply] at happ
  rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h10 h12] at happ
  simp only [Pi.single_apply, h10, h13, ↓reduceIte, add_zero] at happ
  exact one_ne_zero happ

/-- Isometry equivalence identifying `permEvenForm (2 * m + 1)` with
`QuadraticForm.stdMinusZMod2 (m - 1)` when `¬ (m % 4 = 0 ∨ m % 4 = 3)`. -/
noncomputable def geomOrthF2OddMinusIso (m : ℕ) (hm : 1 ≤ m)
    (hmod : ¬ (m % 4 = 0 ∨ m % 4 = 3)) :
    (permEvenForm (2 * m + 1)).IsometryEquiv (QuadraticForm.stdMinusZMod2 (m - 1)) := by
  have h : (permEvenForm (2 * m + 1)).Equivalent (QuadraticForm.stdMinusZMod2 (m - 1)) := by
    have h1 := equivalent_permEvenForm_odd m hm
    rwa [ite_eq_right hmod] at h1
  exact Classical.choice h

/-- **Repaired odd-`n` hyperplane embedding into $O_{n-1}^-(2)$ (`main.tex:305`)**:
for `n = 2 * m + 1` with `m ≥ 2` (`n ≥ 5`) and `¬ (m % 4 = 0 ∨ m % 4 = 3)` (`n ≡ 3, 5 [MOD 8]`),
`S_{2m+1}` embeds faithfully and swap-preservingly into $O_{2m}^-(2)$. -/
noncomputable def geomOrthF2OddMinusEmbed (m : ℕ) (hm : 1 ≤ m)
    (hmod : ¬ (m % 4 = 0 ∨ m % 4 = 3)) :
    Equiv.Perm (Fin (2 * m + 1)) →* orthogonalGroup (QuadraticForm.stdMinusZMod2 (m - 1)) :=
  transportPermOrthF2 (geomOrthF2OddMinusIso m hm hmod) (permEvenF2PermHom (2 * m + 1))

theorem geomOrthF2OddMinusEmbed_isSwap_mem (m : ℕ) (hm : 1 ≤ m)
    (hmod : ¬ (m % 4 = 0 ∨ m % 4 = 3)) {τ : Equiv.Perm (Fin (2 * m + 1))} (hτ : τ.IsSwap) :
    geomOrthF2OddMinusEmbed m hm hmod τ ∈
      orthTransvectionSetF2 (QuadraticForm.stdMinusZMod2 (m - 1)) := by
  dsimp only [geomOrthF2OddMinusEmbed]
  exact transportPermOrthF2_isSwap_mem (fun h ↦ permEvenF2PermHom_isSwap_mem _ h) hτ

theorem geomOrthF2OddMinusEmbed_injective {m : ℕ} (hm : 2 ≤ m)
    (hmod : ¬ (m % 4 = 0 ∨ m % 4 = 3)) :
    Function.Injective (geomOrthF2OddMinusEmbed m (by omega) hmod) := by
  refine injective_of_perm_five_le_swap_ne (by omega) _ ?_
  dsimp only [geomOrthF2OddMinusEmbed]
  refine transportPermOrthF2_swap_ne (by omega) fun heq ↦ ?_
  let i₀ : Fin (2 * m + 1) := ⟨0, by omega⟩
  let i₁ : Fin (2 * m + 1) := ⟨1, by omega⟩
  let i₂ : Fin (2 * m + 1) := ⟨2, by omega⟩
  let i₃ : Fin (2 * m + 1) := ⟨3, by omega⟩
  have h03 : i₀ ≠ i₃ := Fin.ne_of_val_ne (by dsimp only [i₀, i₃]; omega)
  have h10 : i₁ ≠ i₀ := Fin.ne_of_val_ne (by dsimp only [i₁, i₀]; omega)
  have h12 : i₁ ≠ i₂ := Fin.ne_of_val_ne (by dsimp only [i₁, i₂]; omega)
  have h13 : i₁ ≠ i₃ := Fin.ne_of_val_ne (by dsimp only [i₁, i₃]; omega)
  have happ := congrArg (fun g : orthogonalGroup _ ↦
    (g.1 (pairEvenVecF2 i₀ i₃ h03)).1 i₁) heq
  simp only [permEvenF2PermHom, MonoidHom.coe_mk, OneHom.coe_mk, LinearEquiv.coe_mk,
    LinearMap.coe_mk, AddHom.coe_mk, permCoordEquiv_apply, Equiv.swap_inv, pairEvenVecF2_coe,
    Pi.add_apply] at happ
  rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h10 h12] at happ
  simp only [Pi.single_apply, h10, h13, ↓reduceIte, add_zero] at happ
  exact one_ne_zero happ

end OrthogonalF2Geom

end Papers.arxiv_2203_10801
