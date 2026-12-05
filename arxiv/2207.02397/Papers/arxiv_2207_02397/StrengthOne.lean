module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fahim Rahim, Nicholas J. Cavenagh,
   "Row-column factorial designs with strength at least 2", arXiv:2207.02397,
   https://arxiv.org/abs/2207.02397, DOI: https://doi.org/10.1016/j.laa.2023.02.018. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.LatinSquare.EulerConjecture
public import Papers.arxiv_2207_02397.Closure

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Necessary and Sufficient Conditions for Strength-One Row-Column Factorial Designs

Complete proof of the repaired characterization of strength-$1$ row-column factorial designs
$I_k(m, n, q, 1)$ together with the genuine counterexample at $(k, m, n, q) = (3, 2, 2, 2)$ for
Section 1 of Fahim Rahim and Nicholas J. Cavenagh, *Row-column factorial designs with strength at
least $2$* (`arXiv:2207.02397`), formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2207_02397.erratum_prevresult_counterexample`: disproof of the unguarded
  strength-$1$ characterization at $(k, m, n, q) = (3, 2, 2, 2)$.
- `Papers.arxiv_2207_02397.not_existsRCFD_two_two_odd_mul_two_one`: parity obstruction
  excluding $I_2(2, n, 2, 1)$ when $2 \mid n$ and $4 \nmid n$.
- `Papers.arxiv_2207_02397.not_existsRCFD_two_six_six_six_one`: Tarry obstruction excluding
  $I_2(6, 6, 6, 1)$.
- `Papers.arxiv_2207_02397.existsRCFD_prime_pow_strength_one`: prime-power linear construction
  of $I_k(p^u, p^w, p^e, 1)$ for $(p, e, u, w, k) \ne (2, 1, 1, 1, 2)$.
- `Papers.arxiv_2207_02397.existsRCFD_two_six_eighteen_six_one`: explicit $I_2(6, 18, 6, 1)$.
- `Papers.arxiv_2207_02397.existsRCFD_two_six_six_two_one`: explicit $I_2(6, 6, 2, 1)$.
- `Papers.arxiv_2207_02397.existsRCFD_strength_one_iff`: complete necessary and sufficient
  conditions for `ExistsRCFD k m n q 1` when `m ≤ n`.

## Source correspondence

`main.tex` (`lines 178–194`):
- Theorem 1 (, `lines 178–186`): `erratum_prevresult_counterexample`,
  `not_existsRCFD_two_two_odd_mul_two_one`, `not_existsRCFD_two_six_six_six_one`,
  `existsRCFD_prime_pow_strength_one`, `existsRCFD_two_six_eighteen_six_one`,
  `existsRCFD_two_six_six_two_one`, `existsRCFD_strength_one_iff`.

## Formalization Notes

- Theorem 1 (, `lines 178–186`) omits the full-factorial divisibility
  condition $q^k \mid m n$ (as well as positivity / degree bounds $1 \le k$, $1 \le m$,
  $1 \le q$): at $(k, m, n, q) = (3, 2, 2, 2)$, $m \le n$, $q \mid m$, $q \mid n$, and neither
  exception (ii) nor (iii) applies, yet $2^3 = 8 \nmid 4 = 2 \cdot 2$ so no $I_3(2, 2, 2, 1)$
  exists (`erratum_prevresult_counterexample`, repaired in `existsRCFD_strength_one_iff`).
-/

public section

namespace Papers.arxiv_2207_02397

open OrthogonalArray Matrix LatinSquare RowColFactorialDesign

/-! ### Erratum 1 counterexample and necessity of the strength-1 conditions -/

/-- Counterexample at `(k, m, n, q) = (3, 2, 2, 2)` showing that $q \mid m$, $q \mid n$, and
avoiding `(k = 2 ∧ q = 2 ∧ m = 2)` and `(2, 6, 6, 6)` do not suffice for `ExistsRCFD k m n q 1`
without $q^k \mid m n$. -/
theorem erratum_prevresult_counterexample :
    (2 : ℕ) ≤ 2 ∧ (2 ∣ 2 ∧ 2 ∣ 2) ∧ ¬ (3 = 2 ∧ 2 = 2 ∧ 2 = 2) ∧
      (3, 2, 2, 2) ≠ (2, 6, 6, 6) ∧ ¬ ExistsRCFD 3 2 2 2 1 := by
  refine ⟨le_rfl, ⟨dvd_rfl, dvd_rfl⟩, by decide, by decide, fun h ↦ ?_⟩
  have hdvd : 2 ^ 3 ∣ 2 * 2 := (ExistsRCFD.isAdmissible h).triviality.2.2.1
  revert hdvd; decide

/-- Parity obstruction for $I_2(2, n, 2, 1)$: if `ExistsRCFD 2 2 n 2 1` holds, then `4 ∣ n`. -/
theorem not_existsRCFD_two_two_odd_mul_two_one {n : ℕ} (h : ExistsRCFD 2 2 n 2 1) : 4 ∣ n := by
  obtain ⟨D, hD⟩ := existsRCFD_iff.mp h
  obtain ⟨b, rfl⟩ : 2 ∣ n := by simpa using (ExistsRCFD.isAdmissible h).triviality.2.1
  suffices hbeven : ∃ x, 2 * x = b by obtain ⟨c, rfl⟩ := hbeven; exact ⟨c, by ring⟩
  have hcol_ne : ∀ j : Fin (2 * b), ∀ c : Fin 2, D 1 j c ≠ D 0 j c := fun j c hEq ↦ by
    have hbal := (hD.col_oa j).card_filter_col_mul_eq c (D 0 j c)
    simp only [Fintype.card_fin] at hbal
    have hcard : (Finset.univ.filter (fun i : Fin 2 ↦ D i j c = D 0 j c)).card = 2 := by
      rw [Finset.filter_true_of_mem fun i _ ↦ by fin_cases i <;> [rfl; exact hEq]]; rfl
    omega
  have h2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
  have hrow1_00 : ∀ j : Fin (2 * b), (D 1 j = ![0, 0]) ↔ (D 0 j = ![1, 1]) := fun j ↦ by
    have h0 := hcol_ne j 0; have h1 := hcol_ne j 1
    simp only [funext_iff, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rcases h2 (D 0 j 0) with ha | ha <;> rcases h2 (D 0 j 1) with hb | hb <;>
      rcases h2 (D 1 j 0) with hc | hc <;> rcases h2 (D 1 j 1) with hd | hd <;> simp_all
  have hcell00 := hD.isRowColFactorialDesign.cellFiberCount_mul_pow (![0, 0] : Fin 2 → Fin 2)
  rw [cellFiberCount_eq_card_filter] at hcell00; simp only [Fintype.card_fin] at hcell00
  have hfib_eq : (Finset.univ.filter (fun p : Fin 2 × Fin (2 * b) ↦ D p.1 p.2 = ![0, 0])).card =
      (Finset.univ.filter (fun j : Fin (2 * b) ↦ D 0 j = ![0, 0])).card +
        (Finset.univ.filter (fun j : Fin (2 * b) ↦ D 0 j = ![1, 1])).card := by
    have hprod : (Finset.univ.filter (fun p : Fin 2 × Fin (2 * b) ↦ D p.1 p.2 = ![0, 0])).card =
        ∑ i : Fin 2, (Finset.univ.filter (fun j : Fin (2 * b) ↦ D i j = ![0, 0])).card := by
      simp_rw [← Fintype.card_subtype, ← Fintype.card_sigma]
      exact Fintype.card_congr
        { toFun := fun ⟨⟨i, j⟩, hj⟩ ↦ ⟨i, ⟨j, hj⟩⟩, invFun := fun ⟨i, ⟨j, hj⟩⟩ ↦ ⟨(i, j), hj⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    rw [hprod, Fin.sum_univ_two, show Finset.univ.filter (fun j : Fin (2 * b) ↦ D 1 j = ![0, 0]) =
      Finset.univ.filter (fun j : Fin (2 * b) ↦ D 0 j = ![1, 1]) from by
      ext j; simp [hrow1_00 j]]
  have hsplit : ∀ c a : Fin 2,
      (Finset.univ.filter (fun j : Fin (2 * b) ↦ D 0 j c = a)).card =
        (Finset.univ.filter (fun j : Fin (2 * b) ↦ D 0 j c = a ∧ D 0 j (1 - c) = 0)).card +
        (Finset.univ.filter (fun j : Fin (2 * b) ↦ D 0 j c = a ∧ D 0 j (1 - c) = 1)).card := by
    intro c a
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun j _ h1 h2 ↦
      absurd (h1.2.symm.trans h2.2) (by decide))]
    congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    rcases h2 (D 0 j (1 - c)) with hx | hx <;>
      simp [hx, (by decide : (0 : Fin 2) ≠ 1), (by decide : (1 : Fin 2) ≠ 0)]
  have hc0 := (hD.row_oa 0).card_filter_col_mul_eq 0 0
  have hc1 := (hD.row_oa 0).card_filter_col_mul_eq 1 0
  have hc0' := (hD.row_oa 0).card_filter_col_mul_eq 0 1
  simp only [Fintype.card_fin] at hc0 hc1 hc0'
  rw [hsplit 0 0] at hc0; rw [hsplit 1 0] at hc1; rw [hsplit 0 1] at hc0'
  have hvec : ∀ p q : Fin 2, (Finset.univ.filter (fun j : Fin (2 * b) ↦ D 0 j = ![p, q])).card =
      (Finset.univ.filter (fun j : Fin (2 * b) ↦ D 0 j 0 = p ∧ D 0 j 1 = q)).card := fun p q ↦ by
    congr 1; ext j; simp [funext_iff, Fin.forall_fin_two]
  have hswap : ∀ p q : Fin 2,
      (Finset.univ.filter (fun j : Fin (2 * b) ↦ D 0 j 1 = p ∧ D 0 j 0 = q)).card =
        (Finset.univ.filter (fun j : Fin (2 * b) ↦ D 0 j 0 = q ∧ D 0 j 1 = p)).card := fun p q ↦ by
    congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact and_comm
  simp only [show (1 : Fin 2) - 0 = 1 from rfl, show (1 : Fin 2) - 1 = 0 from rfl, hswap]
    at hc0 hc1 hc0'
  rw [hfib_eq, hvec 0 0, hvec 1 1] at hcell00
  exact ⟨(Finset.univ.filter (fun j : Fin (2 * b) ↦ D 0 j 0 = 0 ∧ D 0 j 1 = 0)).card, by omega⟩

/-- Tarry obstruction for $I_2(6, 6, 6, 1)$: no strength-$1$ design of type $I_2(6, 6, 6, 1)$
exists. -/
theorem not_existsRCFD_two_six_six_six_one : ¬ ExistsRCFD 2 6 6 6 1 := by
  intro h; obtain ⟨D, hD⟩ := existsRCFD_iff.mp h
  have hLat : ∀ c : Fin 2, IsLatinSquare (fun i j : Fin 6 ↦ D i j c) := fun c ↦ by
    rw [LatinSquare.isLatinSquare_iff_surjective]; refine ⟨fun i s ↦ ?_, fun j s ↦ ?_⟩
    · have hbal := (hD.row_oa i).card_filter_col_mul_eq c s; simp only [Fintype.card_fin] at hbal
      obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega :
        0 < (Finset.univ.filter (fun j : Fin 6 ↦ D i j c = s)).card)
      exact ⟨j, (Finset.mem_filter.mp hj).2⟩
    · have hbal := (hD.col_oa j).card_filter_col_mul_eq c s; simp only [Fintype.card_fin] at hbal
      obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega :
        0 < (Finset.univ.filter (fun i : Fin 6 ↦ D i j c = s)).card)
      exact ⟨i, (Finset.mem_filter.mp hi).2⟩
  let L₀ : LatinSquare (Fin 6) := ⟨fun i j ↦ D i j 0, (hLat 0).1, (hLat 0).2⟩
  let L₁ : LatinSquare (Fin 6) := ⟨fun i j ↦ D i j 1, (hLat 1).1, (hLat 1).2⟩
  have horth : L₀.Orthogonal L₁ := by
    rw [LatinSquare.orthogonal_iff_surjective]; intro ⟨s₀, s₁⟩
    have hcell := hD.isRowColFactorialDesign.cellFiberCount_mul_pow ![s₀, s₁]
    rw [cellFiberCount_eq_card_filter] at hcell; simp only [Fintype.card_fin] at hcell
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega :
      0 < (Finset.univ.filter (fun p : Fin 6 × Fin 6 ↦ D p.1 p.2 = ![s₀, s₁])).card)
    have hp' := (Finset.mem_filter.mp hp).2
    exact ⟨p, Prod.ext (congrFun hp' 0) (congrFun hp' 1)⟩
  exact LatinSquare.not_orthogonal_of_card_eq_six (Fintype.card_fin 6) L₀ L₁ horth

/-! ### Prime-power linear construction over `ZMod p` -/

private lemma card_fiber_eq_of_affine_surjective {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    [Fintype G] [Fintype H] (f : G →+ H) (hf : Function.Surjective f) (c₀ v : H) :
    Nat.card {g : G // c₀ + f g = v} * Fintype.card H = Fintype.card G := by
  classical
  have hconst : ∀ w : H,
      Nat.card {g : G // c₀ + f g = w} = Nat.card {g : G // f g = 0} := fun w ↦ by
    obtain ⟨g₀, hg₀⟩ := hf (w - c₀)
    have hc₀g : c₀ + f g₀ = w := add_eq_of_eq_sub' hg₀
    exact Nat.card_congr
      { toFun := fun ⟨g, hg⟩ ↦ ⟨g - g₀, by
          rw [map_sub, sub_eq_zero]; exact add_left_cancel (hg.trans hc₀g.symm)⟩
        invFun := fun ⟨z, hz⟩ ↦ ⟨z + g₀, by rw [map_add, hz, zero_add, hc₀g]⟩
        left_inv := fun ⟨g, _⟩ ↦ Subtype.ext (sub_add_cancel g g₀)
        right_inv := fun ⟨z, _⟩ ↦ Subtype.ext (add_sub_cancel_right z g₀) }
  let eqv : ((w : H) × {g : G // c₀ + f g = w}) ≃ G :=
    { toFun := fun x ↦ x.2.1, invFun := fun g ↦ ⟨c₀ + f g, ⟨g, rfl⟩⟩
      left_inv := fun ⟨w, ⟨g, hg⟩⟩ ↦ by subst hg; rfl, right_inv := fun _ ↦ rfl }
  have hsum : ∑ w : H, Nat.card {g : G // c₀ + f g = w} = Fintype.card G := by
    rw [← Fintype.card_congr eqv, Fintype.card_sigma]
    exact Finset.sum_congr rfl fun _ _ ↦ Nat.card_eq_fintype_card
  rw [Finset.sum_congr rfl fun w _ ↦ hconst w, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    ← hconst v, mul_comm] at hsum; exact hsum

private lemma isStrengthOA_one_of_linear {p m e k : ℕ} [Fact p.Prime] (hk : 1 ≤ k)
    (M : Fin k → Fin e → Fin m → ZMod p) (hM : ∀ c : Fin k, LinearIndependent (ZMod p) (M c))
    (shift : Fin k → Fin e → ZMod p) :
    IsStrengthOA 1 (fun (z : Fin m → ZMod p) c d ↦
      shift c d + ∑ i : Fin m, M c d i * z i) := by
  classical
  refine isStrengthOA_iff.mpr ⟨Fintype.card_pos, Fintype.card_pos, by simpa using hk,
    fun emb v ↦ ?_⟩
  let c := emb 0
  let f : (Fin m → ZMod p) →+ (Fin e → ZMod p) :=
    { toFun := fun z d ↦ ∑ i : Fin m, M c d i * z i
      map_zero' := by ext d; simp
      map_add' := fun z₁ z₂ ↦ by ext d; simp [mul_add, Finset.sum_add_distrib] }
  have hf_surj : Function.Surjective f := fun w₀ ↦ by
    obtain ⟨z, hz⟩ := (hM c).vecMul_surjective w₀
    exact ⟨z, funext fun d ↦ by simpa [f, Matrix.vecMul, dotProduct, mul_comm] using congrFun hz d⟩
  have hfib_eq : subtupleFiberCount
      (fun (z : Fin m → ZMod p) c' d ↦ shift c' d + ∑ i : Fin m, M c' d i * z i) emb v =
      Nat.card {z : Fin m → ZMod p // shift c + f z = v 0} := by
    rw [subtupleFiberCount_def]; refine Nat.card_congr (Equiv.subtypeEquivRight fun z ↦ ?_)
    simp only [Fin.forall_fin_one]
    exact ⟨fun h ↦ funext fun d ↦ congrFun h d, fun h ↦ funext fun d ↦ congrFun h d⟩
  rw [hfib_eq, pow_one]; exact card_fiber_eq_of_affine_surjective f hf_surj (shift c) (v 0)

private lemma isRCFD_one_of_linear_blocks {p u w e k : ℕ} [Fact p.Prime]
    (A : Fin k → Fin e → Fin u → ZMod p) (B : Fin k → Fin e → Fin w → ZMod p) (hk : 1 ≤ k)
    (hAB : LinearIndependent (ZMod p)
      (fun q : Fin k × Fin e ↦ Sum.elim (A q.1 q.2) (B q.1 q.2)))
    (hA : ∀ c : Fin k, LinearIndependent (ZMod p) (A c))
    (hB : ∀ c : Fin k, LinearIndependent (ZMod p) (B c)) :
    ExistsRCFD k (p ^ u) (p ^ w) (p ^ e) 1 := by
  classical
  let D : (Fin u → ZMod p) → (Fin w → ZMod p) → Fin k → (Fin e → ZMod p) :=
    fun x y c d ↦ (∑ i : Fin u, A c d i * x i) + (∑ j : Fin w, B c d j * y j)
  let fTotal : ((Fin u → ZMod p) × (Fin w → ZMod p)) →+ (Fin k → Fin e → ZMod p) :=
    { toFun := fun xy ↦ D xy.1 xy.2
      map_zero' := by ext c d; simp [D]
      map_add' := fun xy₁ xy₂ ↦ by
        ext c d; simp only [D, Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add,
          Finset.sum_add_distrib]; ring }
  have hfTotal_surj : Function.Surjective fTotal := fun v ↦ by
    obtain ⟨z, hz⟩ := hAB.vecMul_surjective (fun q : Fin k × Fin e ↦ v q.1 q.2)
    refine ⟨(z ∘ Sum.inl, z ∘ Sum.inr), funext fun c ↦ funext fun d ↦ ?_⟩
    simpa [fTotal, D, Matrix.vecMul, dotProduct, Fintype.sum_sum_type, mul_comm] using
      congrFun hz (c, d)
  have hFF : IsRowColFactorialDesign D := by
    refine isRowColFactorialDesign_iff.mpr ⟨Fintype.card_pos, Fintype.card_pos,
      Fintype.card_pos, fun v ↦ ?_⟩
    rw [cellFiberCount_def]
    have hcard := card_fiber_eq_of_affine_surjective fTotal hfTotal_surj 0 v
    simp only [zero_add, Fintype.card_prod] at hcard
    have hpow : Fintype.card (Fin k → Fin e → ZMod p) =
        Fintype.card (Fin e → ZMod p) ^ k := by simp
    rwa [← hpow]
  exact (IsRCFD.mk hFF
    (fun x ↦ isStrengthOA_one_of_linear hk B hB (fun c d ↦ ∑ i : Fin u, A c d i * x i))
    (fun y ↦ by simpa [D, add_comm] using
      isStrengthOA_one_of_linear hk A hA (fun c d ↦ ∑ j : Fin w, B c d j * y j))
    ).existsRCFD_of_card_eq (by simp [ZMod.card]) (by simp [ZMod.card]) (by simp [ZMod.card])

private lemma linearIndependent_diag_subset {F : Type*} [Field F] {m n : ℕ}
    (f : Fin m → Fin n) (hf : Function.Injective f) (a : Fin m → F) (ha : ∀ i, a i ≠ 0) :
    LinearIndependent F (fun (i : Fin m) (j : Fin n) ↦ if j = f i then a i else 0) := by
  rw [Fintype.linearIndependent_iff]; intro g hg i
  have hcoord := congrFun hg (f i)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hcoord
  rw [Finset.sum_eq_single i] at hcoord
  · simp only [↓reduceIte] at hcoord; exact (mul_eq_zero.mp hcoord).resolve_right (ha i)
  · intro i' _ hi'; simp [hf.ne hi'.symm]
  · intro hi; exact absurd (Finset.mem_univ _) hi

private def blockP (p u w : ℕ) : Matrix (Fin w) (Fin u) (ZMod p) :=
  if ¬ (3 ≤ p) ∧ u = 1 then Matrix.of fun _ _ ↦ 1
  else Matrix.of fun j i ↦ if j.val % u = i.val then 1 else 0

private def blockC (p u w : ℕ) : Matrix (Fin u) (Fin w) (ZMod p) :=
  if 3 ≤ p then Matrix.of fun i j ↦ if j.val = i.val then (2 : ZMod p) else 0
  else if u = 1 then Matrix.of fun _ j ↦ if j.val < 2 then 1 else 0
  else Matrix.of fun i j ↦
    if i.val = 0 then (if j.val = u - 1 then 1 else 0)
    else if i.val = 1 then (if j.val = 0 ∨ j.val = u - 1 then 1 else 0)
    else (if j.val = i.val - 1 then 1 else 0)

private def blockM (p u w : ℕ) : Matrix (Fin u ⊕ Fin w) (Fin u ⊕ Fin w) (ZMod p) :=
  Matrix.fromBlocks 1 (blockC p u w) (blockP p u w) 1

private lemma blockC_eq_ge3 {p u w : ℕ} (hp3 : 3 ≤ p) (i : Fin u) (j : Fin w) :
    blockC p u w i j = if j.val = i.val then (2 : ZMod p) else 0 := by
  dsimp only [blockC]; rw [ite_eq_left hp3]; rfl

private lemma blockC_eq_2_ge2 {u w : ℕ} (hu : 2 ≤ u) (i : Fin u) (j : Fin w) :
    blockC 2 u w i j =
      if i.val = 0 then (if j.val = u - 1 then 1 else 0)
      else if i.val = 1 then (if j.val = 0 ∨ j.val = u - 1 then 1 else 0)
      else (if j.val = i.val - 1 then 1 else 0) := by
  dsimp only [blockC]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; rfl

private lemma blockP_eq_std {p u w : ℕ} (hp : 3 ≤ p ∨ u ≠ 1) (j : Fin w) (i : Fin u) :
    blockP p u w j i = if j.val % u = i.val then 1 else 0 := by
  dsimp only [blockP]; rw [ite_eq_right (by rcases hp with h | h <;> omega)]; rfl

private lemma sum_blockC_ge3 {p u w : ℕ} (hp3 : 3 ≤ p) (a : Fin u → ZMod p) (j : Fin w) :
    ∑ i : Fin u, a i * blockC p u w i j = if hj : j.val < u then 2 * a ⟨j.val, hj⟩ else 0 := by
  split_ifs with hj
  · rw [Finset.sum_eq_single ⟨j.val, hj⟩]
    · simp [blockC, hp3, mul_comm]
    · intro i _ hi; simp [blockC, hp3, show j.val ≠ i.val from fun h ↦ hi (Fin.ext h.symm)]
    · intro hi; exact absurd (Finset.mem_univ _) hi
  · exact Finset.sum_eq_zero fun i _ ↦ by simp [blockC, hp3, show j.val ≠ i.val by omega]

private lemma sum_blockC_2_ge2 {u w : ℕ} (hu : 2 ≤ u) (a : Fin u → ZMod 2) (j : Fin w) :
    ∑ i : Fin u, a i * blockC 2 u w i j =
      if j.val = 0 then a ⟨1, by omega⟩
      else if j.val = u - 1 then a ⟨0, by omega⟩ + a ⟨1, by omega⟩
      else if hj : j.val + 1 < u then a ⟨j.val + 1, hj⟩ else 0 := by
  have h01 : (⟨0, by omega⟩ : Fin u) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  by_cases hj0 : j.val = 0
  · rw [ite_eq_left hj0, Finset.sum_eq_single ⟨1, by omega⟩]
    · simp [blockC_eq_2_ge2 hu, hj0]
    · intro i _ hi; rw [blockC_eq_2_ge2 hu, hj0]
      have hiv : i.val ≠ 1 := fun h ↦ hi (Fin.ext h)
      split_ifs with h0 h1 <;> simp_all [Fin.ext_iff] <;> omega
    · intro h; exact absurd (Finset.mem_univ _) h
  · by_cases hju : j.val = u - 1
    · rw [ite_eq_right hj0, ite_eq_left hju,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨0, by omega⟩),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ _⟩)]
      have hrest : ∑ i ∈ (Finset.univ.erase ⟨0, by omega⟩).erase ⟨1, by omega⟩,
          a i * blockC 2 u w i j = 0 := Finset.sum_eq_zero fun i hi ↦ by
        simp only [Finset.mem_erase] at hi
        have h0 : i.val ≠ 0 := fun hv ↦ hi.2.1 (Fin.ext hv)
        have h1 : i.val ≠ 1 := fun hv ↦ hi.1 (Fin.ext hv)
        rw [blockC_eq_2_ge2 hu, ite_eq_right h0, ite_eq_right h1,
          ite_eq_right (by have := i.isLt; omega), mul_zero]
      rw [hrest, add_zero, blockC_eq_2_ge2 hu, blockC_eq_2_ge2 hu]
      simp [hju, show (1 : ℕ) ≠ 0 by decide]
    · rw [ite_eq_right hj0, ite_eq_right hju]
      by_cases hjp : j.val + 1 < u
      · rw [dite_eq_left hjp, Finset.sum_eq_single ⟨j.val + 1, hjp⟩]
        · rw [blockC_eq_2_ge2 hu, ite_eq_right (by dsimp; omega),
            ite_eq_right (by dsimp; omega), ite_eq_left (by simp)]
          exact mul_one _
        · intro i _ hi; rw [blockC_eq_2_ge2 hu]
          have hiv : i.val ≠ j.val + 1 := fun h ↦ hi (Fin.ext h)
          split_ifs with h0 h1 <;> simp_all [Fin.ext_iff]; omega
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [dite_eq_right hjp]; exact Finset.sum_eq_zero fun i _ ↦ by
          rw [blockC_eq_2_ge2 hu]
          split_ifs with h0 h1 <;> simp_all; omega

private lemma linearIndependent_blockC_row {p u w : ℕ} (hp : p.Prime) (hu : 1 ≤ u) (huw : u ≤ w) :
    LinearIndependent (ZMod p) (blockC p u w).row := by
  have hp_fact : Fact p.Prime := ⟨hp⟩
  have hp2 : 3 ≤ p ∨ p = 2 := by have := hp.two_le; omega
  rw [Fintype.linearIndependent_iff]; intro a ha i
  have hcol : ∀ j : Fin w, ∑ r : Fin u, a r * blockC p u w r j = 0 := fun j ↦ by
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply] using congrFun ha j
  rcases hp2 with hp3 | rfl
  · have hc := hcol ⟨i.val, by omega⟩; rw [sum_blockC_ge3 hp3, dite_eq_left i.isLt] at hc
    exact (mul_eq_zero.mp hc).resolve_left fun h20 ↦ by
      have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h20))
      omega
  · by_cases hu1 : u = 1
    · subst hu1; have hc := hcol ⟨0, by omega⟩
      simp only [Fin.sum_univ_one, blockC, show ¬ (3 ≤ 2) by omega, ↓reduceIte,
        Matrix.of_apply, show (⟨0, by omega⟩ : Fin w).val < 2 by dsimp; omega, mul_one] at hc
      exact (Subsingleton.elim i 0) ▸ hc
    · have hu2 : 2 ≤ u := by omega
      have h1 : a ⟨1, by omega⟩ = 0 := by simpa [sum_blockC_2_ge2 hu2] using hcol ⟨0, by omega⟩
      have h0 : a ⟨0, by omega⟩ = 0 := by
        have hc := hcol ⟨u - 1, by omega⟩
        rwa [sum_blockC_2_ge2 hu2, ite_eq_right (by dsimp; omega), ite_eq_left rfl, h1, add_zero]
          at hc
      by_cases hi0 : i.val = 0; · exact (show i = ⟨0, by omega⟩ from Fin.ext hi0) ▸ h0
      · by_cases hi1 : i.val = 1; · exact (show i = ⟨1, by omega⟩ from Fin.ext hi1) ▸ h1
        · have hc := hcol ⟨i.val - 1, by have := i.isLt; omega⟩
          rw [sum_blockC_2_ge2 hu2, ite_eq_right (by dsimp; omega), ite_eq_right (by dsimp; omega),
            dite_eq_left (by dsimp; have := i.isLt; omega)] at hc
          exact (show (⟨(⟨i.val - 1, by have := i.isLt; omega⟩ : Fin w).val + 1,
            by dsimp; have := i.isLt; omega⟩ : Fin u) = i from Fin.ext (by dsimp; omega)) ▸ hc

private lemma linearIndependent_blockM_row {p u w : ℕ} (hp : p.Prime) (hu : 1 ≤ u) (huw : u ≤ w)
    (hne : ¬ (p = 2 ∧ u = 1 ∧ w = 1)) :
    LinearIndependent (ZMod p) (blockM p u w).row := by
  have hp_fact : Fact p.Prime := ⟨hp⟩
  have hp2 : 3 ≤ p ∨ p = 2 := by have := hp.two_le; omega
  rw [Fintype.linearIndependent_iff]; intro g hg
  let a : Fin u → ZMod p := g ∘ Sum.inl; let b : Fin w → ZMod p := g ∘ Sum.inr
  have hb : ∀ j : Fin w, b j = - ∑ i : Fin u, a i * blockC p u w i j := fun j ↦ by
    have hrow := congrFun hg (Sum.inr j)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply, Pi.zero_apply,
      Fintype.sum_sum_type, blockM, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂,
      Matrix.one_apply] at hrow
    rw [show ∑ j' : Fin w, g (Sum.inr j') * (if j' = j then (1 : ZMod p) else 0) = b j by
      simp [b]] at hrow
    exact eq_neg_of_add_eq_zero_right hrow
  have ha_eq : ∀ i : Fin u,
      a i - ∑ j : Fin w, (∑ i' : Fin u, a i' * blockC p u w i' j) * blockP p u w j i = 0 :=
    fun i ↦ by
      have hrow := congrFun hg (Sum.inl i)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply, Pi.zero_apply,
        Fintype.sum_sum_type, blockM, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁,
        Matrix.one_apply] at hrow
      have h2 : ∑ j : Fin w, g (Sum.inr j) * blockP p u w j i =
          - ∑ j : Fin w, (∑ i' : Fin u, a i' * blockC p u w i' j) * blockP p u w j i := by
        simp_rw [show ∀ j, g (Sum.inr j) = b j from fun _ ↦ rfl, hb, neg_mul,
          Finset.sum_neg_distrib]
      rwa [show ∑ i' : Fin u, g (Sum.inl i') * (if i' = i then (1 : ZMod p) else 0) = a i by
        simp [a], h2, ← sub_eq_add_neg] at hrow
  have ha : ∀ i : Fin u, a i = 0 := by
    rcases hp2 with hp3 | rfl
    · intro i; have hi := ha_eq i
      have hsum : ∑ j : Fin w,
          (∑ i' : Fin u, a i' * blockC p u w i' j) * blockP p u w j i = 2 * a i := by
        rw [Finset.sum_eq_single ⟨i.val, by omega⟩]
        · rw [sum_blockC_ge3 hp3, dite_eq_left i.isLt, blockP_eq_std (Or.inl hp3),
            ite_eq_left (Nat.mod_eq_of_lt i.isLt), mul_one]
        · intro j _ hj; rw [sum_blockC_ge3 hp3, blockP_eq_std (Or.inl hp3)]
          split_ifs with hlt hmod
          · exact absurd (Fin.ext (by rwa [Nat.mod_eq_of_lt hlt] at hmod)) hj
          · exact mul_zero _
          · exact zero_mul _
          · exact zero_mul _
        · exact fun h ↦ absurd (Finset.mem_univ _) h
      rw [hsum, show a i - 2 * a i = -a i by ring, neg_eq_zero] at hi; exact hi
    · by_cases hu1 : u = 1
      · subst hu1; have hw2 : 2 ≤ w := by omega
        intro i; rw [Subsingleton.elim i 0]; have hi := ha_eq 0
        have hsum : ∑ j : Fin w,
            (∑ i' : Fin 1, a i' * blockC 2 1 w i' j) * blockP 2 1 w j 0 = 0 := by
          rw [← Finset.sum_subset
            (Finset.subset_univ ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin w)))]
          · rw [Finset.sum_pair (by simp [Fin.ext_iff])]
            simp [blockC, blockP, show ¬ (3 ≤ 2) by omega, CharTwo.add_self_eq_zero]
          · intro j _ hj; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
            have hj2 : ¬ j.val < 2 := fun h ↦ by
              rcases (by omega : j.val = 0 ∨ j.val = 1) with hv | hv
              · exact hj.1 (Fin.ext hv)
              · exact hj.2 (Fin.ext hv)
            have h0 : blockC 2 1 w 0 j = 0 := by
              simp only [blockC, show ¬ (3 ≤ 2) by omega, ↓reduceIte, Matrix.of_apply,
                ite_eq_right hj2]
            simp only [Fin.sum_univ_one, h0, mul_zero, zero_mul]
        rwa [hsum, sub_zero] at hi
      · have hu2 : 2 ≤ u := by omega
        have hstep : ∀ i : Fin u,
            a i = ∑ i' : Fin u, a i' * blockC 2 u w i' ⟨i.val, by omega⟩ := fun i ↦ by
          have hi := ha_eq i
          have hsum : ∑ j : Fin w, (∑ i' : Fin u, a i' * blockC 2 u w i' j) * blockP 2 u w j i =
              ∑ i' : Fin u, a i' * blockC 2 u w i' ⟨i.val, by omega⟩ := by
            rw [Finset.sum_eq_single ⟨i.val, by omega⟩]
            · rw [blockP_eq_std (Or.inr hu1), ite_eq_left (Nat.mod_eq_of_lt i.isLt), mul_one]
            · intro j _ hj; rw [blockP_eq_std (Or.inr hu1)]
              by_cases hj_lt : j.val < u
              · rw [ite_eq_right (by rw [Nat.mod_eq_of_lt hj_lt]; exact fun h ↦ hj (Fin.ext h)),
                  mul_zero]
              · rw [sum_blockC_2_ge2 hu2, ite_eq_right (by omega), ite_eq_right (by omega),
                  dite_eq_right (by omega), zero_mul]
            · exact fun h ↦ absurd (Finset.mem_univ _) h
          rwa [hsum, sub_eq_zero] at hi
        have ha01 : a ⟨0, by omega⟩ = a ⟨1, by omega⟩ := by
          simpa [sum_blockC_2_ge2 hu2] using hstep ⟨0, by omega⟩
        have hadown : ∀ d : ℕ, d ≤ u - 2 → a ⟨u - 1 - d, by omega⟩ = 0 := fun d ↦ by
          induction d with
          | zero =>
            intro _; have h := hstep ⟨u - 1, by omega⟩
            rwa [sum_blockC_2_ge2 hu2, ite_eq_right (by dsimp; omega), ite_eq_left rfl, ha01,
              CharTwo.add_self_eq_zero] at h
          | succ d ih =>
            intro hd; have h := hstep ⟨u - 1 - (d + 1), by omega⟩
            rw [sum_blockC_2_ge2 hu2, ite_eq_right (by dsimp; omega),
              ite_eq_right (by dsimp; omega), dite_eq_left (by dsimp; omega)] at h
            rw [show (⟨(⟨u - 1 - (d + 1), by omega⟩ : Fin w).val + 1,
              by dsimp; omega⟩ : Fin u) = ⟨u - 1 - d, by omega⟩ from Fin.ext (by dsimp; omega)]
              at h
            exact h.trans (ih (by omega))
        have ha1 : a ⟨1, by omega⟩ = 0 :=
          (show (⟨u - 1 - (u - 2), by omega⟩ : Fin u) = ⟨1, by omega⟩ from
            Fin.ext (by dsimp; omega)) ▸ hadown (u - 2) le_rfl
        intro i; by_cases hi0 : i.val = 0
        · exact (show i = ⟨0, by omega⟩ from Fin.ext hi0) ▸ (ha01.trans ha1)
        · have := i.isLt
          exact (show (⟨u - 1 - (u - 1 - i.val), by omega⟩ : Fin u) = i from
            Fin.ext (by dsimp; omega)) ▸ hadown (u - 1 - i.val) (by omega)
  rintro (i | j); · exact ha i
  · change b j = 0; simp [hb j, ha]

private lemma existsRCFD_one_two_two_two_one : ExistsRCFD 1 2 2 2 1 := by
  let D : Fin 2 → Fin 2 → Fin 1 → Fin 2 := fun i j _ ↦ if i = j then 0 else 1
  rw [existsRCFD_iff]
  refine ⟨D, isRCFD_iff.mpr ⟨isRowColFactorialDesign_iff.mpr
    ⟨Fintype.card_pos, Fintype.card_pos, Fintype.card_pos, fun v ↦ ?_⟩,
    fun i ↦ isStrengthOA_iff.mpr
      ⟨Fintype.card_pos, Fintype.card_pos, by decide, fun emb w ↦ ?_⟩,
    fun j ↦ isStrengthOA_iff.mpr
      ⟨Fintype.card_pos, Fintype.card_pos, by decide, fun emb w ↦ ?_⟩⟩⟩
  · rw [cellFiberCount_eq_card_filter, show Finset.univ.filter (fun p : Fin 2 × Fin 2 ↦
      D p.1 p.2 = v) = Finset.univ.filter (fun p : Fin 2 × Fin 2 ↦ D p.1 p.2 0 = v 0) from by
      ext p; simp [funext_iff, Fin.forall_fin_one]]
    exact (by decide : ∀ w' : Fin 2, (Finset.univ.filter (fun p : Fin 2 × Fin 2 ↦
      D p.1 p.2 0 = w')).card * 2 ^ 1 = 2 * 2) (v 0)
  · rw [subtupleFiberCount_eq_card_filter, Fintype.card_fin, pow_one, show Finset.univ.filter
      (fun j : Fin 2 ↦ ∀ t : Fin 1, D i j (emb t) = w t) = Finset.univ.filter (fun j : Fin 2 ↦
      D i j 0 = w 0) from by ext j; simp [Fin.forall_fin_one, Subsingleton.elim (emb 0) 0]]
    exact (by decide : ∀ i' v' : Fin 2, (Finset.univ.filter (fun j : Fin 2 ↦
      D i' j 0 = v')).card * 2 = 2) i (w 0)
  · rw [subtupleFiberCount_eq_card_filter, Fintype.card_fin, pow_one, show Finset.univ.filter
      (fun i : Fin 2 ↦ ∀ t : Fin 1, D i j (emb t) = w t) = Finset.univ.filter (fun i : Fin 2 ↦
      D i j 0 = w 0) from by ext i; simp [Fin.forall_fin_one, Subsingleton.elim (emb 0) 0]]
    exact (by decide : ∀ j' v' : Fin 2, (Finset.univ.filter (fun i : Fin 2 ↦
      D i j' 0 = v')).card * 2 = 2) j (w 0)

private lemma existsRCFD_prime_pow_strength_one_of_le (p e u w k : ℕ) (hp : p.Prime)
    (he : 1 ≤ e) (heu : e ≤ u) (huw : u ≤ w) (hk : 1 ≤ k) (hek : e * k ≤ u + w)
    (hne : ¬ (p = 2 ∧ e = 1 ∧ u = 1 ∧ w = 1 ∧ k = 2)) :
    ExistsRCFD k (p ^ u) (p ^ w) (p ^ e) 1 := by
  have hp_fact : Fact p.Prime := ⟨hp⟩; have hu1 : 1 ≤ u := by omega
  by_cases h211 : p = 2 ∧ u = 1 ∧ w = 1
  · rcases h211 with ⟨rfl, rfl, rfl⟩
    obtain rfl : e = 1 := by omega
    obtain rfl : k = 1 := by omega
    simpa using existsRCFD_one_two_two_two_one
  · have hM_row := linearIndependent_blockM_row hp hu1 huw h211
    have hC_row := linearIndependent_blockC_row hp hu1 huw
    have hebd : ∀ (c : Fin k) (d : Fin e), ¬ c.val * e + d.val < u →
        c.val * e + d.val - u < w := fun c d hnu ↦ by
      have h1 : (c.val + 1) * e ≤ k * e := Nat.mul_le_mul_right e (by omega : c.val + 1 ≤ k)
      have h2 : c.val * e + d.val < (c.val + 1) * e := by
        rw [add_mul, one_mul]; exact Nat.add_lt_add_left d.isLt _
      have h3 : k * e = e * k := mul_comm k e
      omega
    let emb : Fin k × Fin e → Fin u ⊕ Fin w := fun (c, d) ↦
      if h : c.val * e + d.val < u then Sum.inl ⟨c.val * e + d.val, h⟩
      else Sum.inr ⟨c.val * e + d.val - u, hebd c d h⟩
    have hemb_inj : Function.Injective emb := fun ⟨c₁, d₁⟩ ⟨c₂, d₂⟩ heq ↦ by
      have hval : c₁.val * e + d₁.val = c₂.val * e + d₂.val := by
        dsimp only [emb] at heq
        by_cases h1 : c₁.val * e + d₁.val < u <;> by_cases h2 : c₂.val * e + d₂.val < u
        · rw [dite_eq_left h1, dite_eq_left h2] at heq; simpa [Fin.ext_iff] using heq
        · rw [dite_eq_left h1, dite_eq_right h2] at heq; cases heq
        · rw [dite_eq_right h1, dite_eq_left h2] at heq; cases heq
        · rw [dite_eq_right h1, dite_eq_right h2] at heq
          simp only [Sum.inr.injEq, Fin.ext_iff] at heq; omega
      have hc : c₁.val = c₂.val := by
        by_contra hnc; rcases lt_or_gt_of_ne hnc with hlt | hgt
        · have h1 := Nat.mul_le_mul_right e (by omega : c₁.val + 1 ≤ c₂.val)
          rw [add_mul, one_mul] at h1; have := d₁.isLt; have := d₂.isLt; omega
        · have h1 := Nat.mul_le_mul_right e (by omega : c₂.val + 1 ≤ c₁.val)
          rw [add_mul, one_mul] at h1; have := d₁.isLt; have := d₂.isLt; omega
      exact Prod.ext (Fin.ext hc) (Fin.ext (by
        have h' := hval; rw [hc] at h'; exact Nat.add_left_cancel h'))
    let A_blk : Fin k → Fin e → Fin u → ZMod p := fun c d i ↦ blockM p u w (emb (c, d)) (Sum.inl i)
    let B_blk : Fin k → Fin e → Fin w → ZMod p := fun c d j ↦ blockM p u w (emb (c, d)) (Sum.inr j)
    have hAB_li : LinearIndependent (ZMod p)
        (fun q : Fin k × Fin e ↦ Sum.elim (A_blk q.1 q.2) (B_blk q.1 q.2)) := by
      have hrow_eq : (fun q : Fin k × Fin e ↦ Sum.elim (A_blk q.1 q.2) (B_blk q.1 q.2)) =
          (blockM p u w).row ∘ emb := by ext q (i | j) <;> rfl
      rw [hrow_eq]; exact hM_row.comp emb hemb_inj
    have hp2 : 3 ≤ p ∨ p = 2 := by have := hp.two_le; omega
    have hA : ∀ c : Fin k, LinearIndependent (ZMod p) (A_blk c) := fun c ↦ by
      by_cases hu_eq1 : u = 1
      · subst hu_eq1; obtain rfl : e = 1 := by omega
        have ha_eq : ∀ d i, A_blk c d i = 1 := fun d i ↦ by
          obtain rfl : d = 0 := Subsingleton.elim _ _; obtain rfl : i = 0 := Subsingleton.elim _ _
          dsimp only [A_blk, emb, blockM]
          by_cases hc0 : c.val * 1 + (0 : Fin 1).val < 1
          · rw [dite_eq_left hc0, Matrix.fromBlocks_apply₁₁, Matrix.one_apply,
              ite_eq_left (Subsingleton.elim _ _)]
          · rw [dite_eq_right hc0, Matrix.fromBlocks_apply₂₁]
            rcases hp2 with hp3 | rfl
            · rw [blockP_eq_std (Or.inl hp3), Nat.mod_one, Fin.val_zero, ite_eq_left rfl]
            · simp [blockP, show ¬ (3 ≤ 2) by omega]
        rw [Fintype.linearIndependent_iff]; intro g hg d
        have hcoord := congrFun hg 0
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_one,
          ha_eq, mul_one, Pi.zero_apply] at hcoord
        exact (Subsingleton.elim d 0) ▸ hcoord
      · let f : Fin e → Fin u := fun d ↦
          if h : c.val * e + d.val < u then ⟨c.val * e + d.val, h⟩
          else ⟨(c.val * e + d.val - u) % u, Nat.mod_lt _ hu1⟩
        have hf_inj : Function.Injective f := fun d₁ d₂ heq ↦ by
          have hmod_step : ∀ d : Fin e, c.val * e + d.val ≡ (f d).val [MOD u] := fun d ↦ by
            dsimp only [f]; by_cases h : c.val * e + d.val < u
            · rw [dite_eq_left h]
            · rw [dite_eq_right h]; dsimp only
              have hadd := (Nat.mod_modEq (c.val * e + d.val - u) u).symm.add_right u
              rwa [Nat.sub_add_cancel (by omega), Nat.ModEq, Nat.add_mod_right] at hadd
          have hmod_d := Nat.ModEq.add_left_cancel' (c.val * e)
            ((hmod_step d₁).trans (by rw [congrArg Fin.val heq]; exact (hmod_step d₂).symm))
          rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod_d
          exact Fin.ext hmod_d
        have hA_eq : A_blk c = fun d i ↦ if i = f d then (1 : ZMod p) else 0 := by
          ext d i; dsimp only [A_blk, emb, f, blockM]
          by_cases h : c.val * e + d.val < u
          · simp only [h, ↓reduceDIte, Matrix.fromBlocks_apply₁₁, Matrix.one_apply, eq_comm]
          · simp only [h, ↓reduceDIte, Matrix.fromBlocks_apply₂₁, blockP_eq_std (Or.inr hu_eq1)]
            simp [show ((c.val * e + d.val - u) % u = i.val) ↔
              (i = ⟨(c.val * e + d.val - u) % u, Nat.mod_lt _ hu1⟩) from
              ⟨fun hv ↦ Fin.ext hv.symm, fun hv ↦ (congrArg Fin.val hv).symm⟩]
        rw [hA_eq]; exact linearIndependent_diag_subset f hf_inj (fun _ ↦ 1) (fun _ ↦ one_ne_zero)
    have hB : ∀ c : Fin k, LinearIndependent (ZMod p) (B_blk c) := fun c ↦ by
      by_cases htop : c.val * e + e ≤ u
      · let f : Fin e → Fin u := fun d ↦ ⟨c.val * e + d.val, by linarith [d.isLt]⟩
        have hB_eq : B_blk c = fun d ↦ (blockC p u w).row (f d) := by
          ext d j
          simp only [B_blk, emb, dite_eq_left (by linarith [d.isLt] : c.val * e + d.val < u),
            blockM, Matrix.fromBlocks_apply₁₂, Matrix.row_apply, f]
        rw [hB_eq]; exact hC_row.comp f fun _ _ h ↦ Fin.ext (by
          have := congrArg Fin.val h; simp only [f] at this; omega)
      · by_cases hbot : u ≤ c.val * e
        · let f : Fin e → Fin w := fun d ↦ ⟨c.val * e + d.val - u, hebd c d (by omega)⟩
          have hB_eq : B_blk c = fun d j ↦ if j = f d then (1 : ZMod p) else 0 := by
            ext d j
            simp only [B_blk, emb, dite_eq_right (by omega : ¬ c.val * e + d.val < u), blockM,
              Matrix.fromBlocks_apply₂₂, Matrix.one_apply, eq_comm, f]
          rw [hB_eq]; exact linearIndependent_diag_subset f (fun _ _ h ↦ Fin.ext (by
            have := congrArg Fin.val h; simp only [f] at this; omega)) (fun _ ↦ 1)
            (fun _ ↦ one_ne_zero)
        · have he2 : 2 ≤ e := by
            by_contra h; have he1 : e = 1 := by omega
            rw [he1, mul_one] at htop hbot; omega
          have hc1 : 1 ≤ c.val := by
            by_contra hc0; have hcz : c.val = 0 := by omega
            rw [hcz, zero_mul, zero_add] at htop; omega
          have hce : e ≤ c.val * e := Nat.le_mul_of_pos_left e hc1
          let f : Fin e → Fin w := fun d ↦
            if h : c.val * e + d.val < u then
              if 3 ≤ p then ⟨c.val * e + d.val, by omega⟩ else ⟨c.val * e + d.val - 1, by omega⟩
            else ⟨c.val * e + d.val - u, hebd c d h⟩
          have hf_inj : Function.Injective f := fun d₁ d₂ heq ↦ by
            have hval := congrArg Fin.val heq
            have h12 : ∀ d : Fin e, (f d).val = if c.val * e + d.val < u then
                (if 3 ≤ p then c.val * e + d.val else c.val * e + d.val - 1)
                else c.val * e + d.val - u := fun d ↦ by
              dsimp only [f]; split_ifs <;> rfl
            rw [h12 d₁, h12 d₂] at hval; have := d₁.isLt; have := d₂.isLt
            split_ifs at hval <;> exact Fin.ext (by omega)
          let diag : Fin e → ZMod p := fun d ↦
            if c.val * e + d.val < u ∧ 3 ≤ p then (2 : ZMod p) else 1
          have hdiag : ∀ d, diag d ≠ 0 := fun d ↦ by
            dsimp only [diag]; split_ifs with h
            · intro h20
              have := Nat.le_of_dvd (by decide)
                ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h20))
              omega
            · exact one_ne_zero
          have hB_eq : B_blk c = fun d j ↦ if j = f d then diag d else 0 := by
            ext d j; dsimp only [B_blk, emb, f, diag, blockM]
            by_cases hlt : c.val * e + d.val < u
            · rw [dite_eq_left hlt, Matrix.fromBlocks_apply₁₂]
              rcases hp2 with hp3 | rfl
              · simp only [hlt, hp3, and_self, ↓reduceIte, blockC_eq_ge3 hp3]
                split_ifs with h1 h2 <;> simp_all [Fin.ext_iff]
              · have h2ge : 2 ≤ c.val * e + d.val := by omega
                simp only [hlt, show ¬ (3 ≤ 2) by omega, ↓reduceDIte, and_false, ↓reduceIte,
                  blockC_eq_2_ge2 (by omega : 2 ≤ u)]
                rw [ite_eq_right (by omega), ite_eq_right (by omega)]
                split_ifs with h1 h2 <;> simp_all [Fin.ext_iff]
            · simp only [hlt, ↓reduceDIte, false_and, ↓reduceIte, Matrix.fromBlocks_apply₂₂,
                Matrix.one_apply, eq_comm]
          rw [hB_eq]; exact linearIndependent_diag_subset f hf_inj diag hdiag
    exact isRCFD_one_of_linear_blocks A_blk B_blk hk hAB_li hA hB

/-- Prime-power strength-`1` design: for prime `p`, `1 ≤ e ≤ u`, `e ≤ w`, `1 ≤ k`, `e * k ≤ u + w`,
and `(p, e, u, w, k) ≠ (2, 1, 1, 1, 2)`, there exists $I_k(p^u, p^w, p^e, 1)$. -/
theorem existsRCFD_prime_pow_strength_one {p e u w k : ℕ} (hp : p.Prime)
    (he : 1 ≤ e) (heu : e ≤ u) (hew : e ≤ w) (hk : 1 ≤ k) (hek : e * k ≤ u + w)
    (hne : ¬ (p = 2 ∧ e = 1 ∧ u = 1 ∧ w = 1 ∧ k = 2)) :
    ExistsRCFD k (p ^ u) (p ^ w) (p ^ e) 1 := by
  rcases le_total u w with huw | hwu
  · exact existsRCFD_prime_pow_strength_one_of_le p e u w k hp he heu huw hk hek hne
  · exact (existsRCFD_prime_pow_strength_one_of_le p e w u k hp he hew hwu hk (by omega)
      (fun ⟨h1, h2, h3, h4, h5⟩ ↦ hne ⟨h1, h2, h4, h3, h5⟩)).symm

/-! ### Base cases for `k = 2` with `v₂(q) = v₂(m) = v₂(n) = 1` and full Theorem 1 -/

private lemma existsRCFD_two_of_orthogonal_latinSquare {q : ℕ} (hq : 1 ≤ q)
    (hL : ∃ L₁ L₂ : LatinSquare (Fin q), L₁.Orthogonal L₂) : ExistsRCFD 2 q q q 1 := by
  obtain ⟨L₁, L₂, horth⟩ := hL
  let D : Fin q → Fin q → Fin 2 → Fin q := fun i j c ↦ if c = 0 then L₁ i j else L₂ i j
  let heqv : (Fin 2 → Fin q) ≃ Fin q × Fin q :=
    ⟨fun v ↦ (v 0, v 1), fun p c ↦ if c = 0 then p.1 else p.2,
      fun v ↦ funext fun c ↦ by fin_cases c <;> rfl, fun ⟨_, _⟩ ↦ rfl⟩
  have hbij : Function.Bijective (fun p : Fin q × Fin q ↦ D p.1 p.2) := by
    have hcomp : heqv ∘ (fun p : Fin q × Fin q ↦ D p.1 p.2) =
        fun p : Fin q × Fin q ↦ (L₁ p.1 p.2, L₂ p.1 p.2) := by ext p : 1; simp [heqv, D]
    exact (heqv.bijective.of_comp_iff' _).mp (hcomp ▸ LatinSquare.orthogonal_iff.mp horth)
  have hne : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  have hoa : ∀ {f : Fin q → Fin 2 → Fin q}, (∀ c : Fin 2, Function.Bijective (fun x ↦ f x c)) →
      IsStrengthOA 1 f := fun {f} hf ↦ by
    refine isStrengthOA_iff.mpr ⟨by simpa using (by omega : 0 < q),
      by simpa using (by omega : 0 < q), by decide, fun emb w ↦ ?_⟩
    rw [subtupleFiberCount_def, pow_one, Fintype.card_fin]
    have hcard : Nat.card {x : Fin q // ∀ j : Fin 1, f x (emb j) = w j} = 1 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_eq_one_iff]
      obtain ⟨x₀, hx₀⟩ := (hf (emb 0)).surjective (w 0)
      refine ⟨⟨x₀, fun j ↦ by rw [Subsingleton.elim j 0]; exact hx₀⟩,
        fun ⟨x, hx⟩ ↦ Subtype.ext ((hf (emb 0)).injective ((hx 0).trans hx₀.symm))⟩
    rw [hcard, one_mul]
  refine (IsRCFD.mk (isRowColFactorialDesign_of_bijective hbij) (fun i ↦ hoa fun c ↦ ?_)
    (fun j ↦ hoa fun c ↦ ?_)).existsRCFD_of_card_eq (Fintype.card_fin q)
    (Fintype.card_fin q) (Fintype.card_fin q)
  · fin_cases c <;> [exact L₁.row_bijective i; exact L₂.row_bijective i]
  · fin_cases c <;> [exact L₁.col_bijective j; exact L₂.col_bijective j]

private def seed6x18 (i j : Fin 6) : Fin 6 × Fin 6 :=
  (#[#[(5, 0), (1, 3), (0, 5), (0, 0), (3, 4), (3, 0)],
     #[(4, 4), (5, 2), (3, 4), (2, 1), (1, 0), (0, 3)],
     #[(2, 2), (4, 1), (1, 0), (4, 5), (2, 5), (5, 4)],
     #[(0, 3), (0, 4), (5, 2), (5, 2), (5, 1), (1, 5)],
     #[(1, 1), (3, 5), (4, 1), (1, 4), (4, 3), (2, 1)],
     #[(3, 5), (2, 0), (2, 3), (3, 3), (0, 2), (4, 2)]][i.val]!)[j.val]!

private def design6x18 (i : Fin 6) (jy : Fin 6 × Fin 3) (c : Fin 2) : Fin 6 :=
  let s := seed6x18 i jy.1
  if c = 0 then ⟨3 * (s.1.val / 3) + (s.1.val + jy.2.val) % 3, by omega⟩
  else ⟨3 * (s.2.val / 3) + (s.2.val + 2 * jy.2.val) % 3, by omega⟩

/-- Explicit strength-$1$ design of type $I_2(6, 18, 6, 1)$. -/
theorem existsRCFD_two_six_eighteen_six_one : ExistsRCFD 2 6 18 6 1 := by
  have hcell : ∀ v : Fin 2 → Fin 6, cellFiberCount design6x18 v * 6 ^ 2 = 6 * 18 := fun v ↦ by
    rw [cellFiberCount_eq_card_filter, show Finset.univ.filter (fun p : Fin 6 × (Fin 6 × Fin 3) ↦
      design6x18 p.1 p.2 = v) = Finset.univ.filter (fun p : Fin 6 × (Fin 6 × Fin 3) ↦
      design6x18 p.1 p.2 0 = v 0 ∧ design6x18 p.1 p.2 1 = v 1) from by
      ext p; simp [funext_iff, Fin.forall_fin_two]]
    have hpair : ∀ v₀ v₁ : Fin 6, (Finset.univ.filter (fun p : Fin 6 × (Fin 6 × Fin 3) ↦
        design6x18 p.1 p.2 0 = v₀ ∧ design6x18 p.1 p.2 1 = v₁)).card = 3 := fun v₀ v₁ ↦ by
      fin_cases v₀ <;> fin_cases v₁ <;> decide
    rw [hpair (v 0) (v 1)]; norm_num
  have hrow : ∀ i : Fin 6, IsStrengthOA 1 (design6x18 i) := fun i ↦ by
    refine isStrengthOA_iff.mpr ⟨by simp, by simp, by simp, fun emb w ↦ ?_⟩
    rw [subtupleFiberCount_eq_card_filter, Fintype.card_fin, pow_one]
    have hc : ∀ c s, (Finset.univ.filter (fun jy : Fin 6 × Fin 3 ↦ design6x18 i jy c = s)).card
        * 6 = 18 := by fin_cases i <;> decide
    simpa [Fin.forall_fin_one] using hc (emb 0) (w 0)
  have hcol : ∀ jy : Fin 6 × Fin 3, IsStrengthOA 1 (fun i ↦ design6x18 i jy) := fun jy ↦ by
    refine isStrengthOA_iff.mpr ⟨by simp, by simp, by simp, fun emb w ↦ ?_⟩
    rw [subtupleFiberCount_eq_card_filter, Fintype.card_fin, pow_one]
    have hc : ∀ c s, (Finset.univ.filter (fun i : Fin 6 ↦ design6x18 i jy c = s)).card
        * 6 = 6 := by rcases jy with ⟨j, y⟩; fin_cases j <;> fin_cases y <;> decide
    simpa [Fin.forall_fin_one] using hc (emb 0) (w 0)
  exact (IsRCFD.mk
    (isRowColFactorialDesign_iff.mpr ⟨by simp, by simp, by simp, by simpa using hcell⟩)
    hrow hcol).existsRCFD_of_card_eq (by simp) (by simp) (by simp)

private def design6x6 (i j : Fin 6) (c : Fin 2) : Fin 2 :=
  (#[#[![0, 1], ![0, 0], ![0, 0], ![1, 0], ![1, 1], ![1, 1]],
     #[![1, 1], ![1, 1], ![1, 1], ![0, 0], ![0, 0], ![0, 0]],
     #[![0, 1], ![1, 0], ![1, 0], ![1, 1], ![0, 1], ![0, 0]],
     #[![1, 0], ![1, 0], ![0, 0], ![0, 1], ![0, 1], ![1, 1]],
     #[![1, 0], ![0, 1], ![1, 1], ![0, 0], ![1, 0], ![0, 1]],
     #[![0, 0], ![0, 1], ![0, 1], ![1, 1], ![1, 0], ![1, 0]]][i.val]!)[j.val]! c

private def design6x4 (i : Fin 6) (j : Fin 4) (c : Fin 2) : Fin 2 :=
  (#[#[![0, 0], ![0, 1], ![1, 0], ![1, 1]],
     #[![0, 1], ![0, 0], ![1, 1], ![1, 0]],
     #[![1, 0], ![1, 1], ![0, 0], ![0, 1]],
     #[![1, 1], ![1, 0], ![0, 1], ![0, 0]],
     #[![0, 0], ![0, 1], ![1, 0], ![1, 1]],
     #[![1, 1], ![1, 0], ![0, 1], ![0, 0]]][i.val]!)[j.val]! c

private lemma isRCFD_binary_of_checks {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (D : Fin m → Fin n → Fin 2 → Fin 2)
    (hcell : ∀ v₀ v₁ : Fin 2, (Finset.univ.filter
      (fun p : Fin m × Fin n ↦ D p.1 p.2 0 = v₀ ∧ D p.1 p.2 1 = v₁)).card * 4 = m * n)
    (hrow : ∀ i : Fin m, ∀ c w : Fin 2,
      (Finset.univ.filter (fun j : Fin n ↦ D i j c = w)).card * 2 = n)
    (hcol : ∀ j : Fin n, ∀ c w : Fin 2,
      (Finset.univ.filter (fun i : Fin m ↦ D i j c = w)).card * 2 = m) :
    IsRCFD 1 D :=
  IsRCFD.mk
    (isRowColFactorialDesign_iff.mpr ⟨by simpa using hm, by simpa using hn, by simp, fun v ↦ by
      rw [cellFiberCount_eq_card_filter, show Finset.univ.filter (fun p : Fin m × Fin n ↦
        D p.1 p.2 = v) = Finset.univ.filter (fun p : Fin m × Fin n ↦
        D p.1 p.2 0 = v 0 ∧ D p.1 p.2 1 = v 1) from by ext p; simp [funext_iff, Fin.forall_fin_two]]
      simpa using hcell (v 0) (v 1)⟩)
    (fun i ↦ isStrengthOA_iff.mpr ⟨by simpa using hn, by simp, by simp, fun emb w ↦ by
      rw [subtupleFiberCount_eq_card_filter, Fintype.card_fin, pow_one]
      simpa [Fin.forall_fin_one] using hrow i (emb 0) (w 0)⟩)
    (fun j ↦ isStrengthOA_iff.mpr ⟨by simpa using hm, by simp, by simp, fun emb w ↦ by
      rw [subtupleFiberCount_eq_card_filter, Fintype.card_fin, pow_one]
      simpa [Fin.forall_fin_one] using hcol j (emb 0) (w 0)⟩)

/-- Explicit strength-$1$ design of type $I_2(6, 6, 2, 1)$. -/
theorem existsRCFD_two_six_six_two_one : ExistsRCFD 2 6 6 2 1 :=
  (isRCFD_binary_of_checks (by decide) (by decide) design6x6
    (by decide) (by decide) (by decide)).existsRCFD_of_card_eq (by simp) (by simp) (by simp)

private lemma existsRCFD_two_six_four_two_one : ExistsRCFD 2 6 4 2 1 :=
  (isRCFD_binary_of_checks (by decide) (by decide) design6x4
    (by decide) (by decide) (by decide)).existsRCFD_of_card_eq (by simp) (by simp) (by simp)

private lemma existsRCFD_two_six_cols {b : ℕ} (hb : 2 ≤ b) : ExistsRCFD 2 6 (6 * b) 6 1 := by
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    rcases (by omega : b = 2 ∨ b = 3 ∨ 4 ≤ b) with rfl | rfl | hb4
    · have h2 : ExistsRCFD 2 2 4 2 1 := by
        simpa using @existsRCFD_prime_pow_strength_one 2 1 1 2 2 Nat.prime_two
          le_rfl le_rfl (by decide) (by decide) (by decide) (by decide)
      have h3 : ExistsRCFD 2 3 3 3 1 := by
        simpa using @existsRCFD_prime_pow_strength_one 3 1 1 1 2 Nat.prime_three
          le_rfl le_rfl le_rfl (by decide) (by decide) (by decide)
      simpa using ExistsRCFD.mul h2 h3
    · simpa using existsRCFD_two_six_eighteen_six_one
    · simpa [show 6 * 2 + 6 * (b - 2) = 6 * b by omega] using
        ExistsRCFD.add_cols (ih 2 (by omega) le_rfl) (ih (b - 2) (by omega) (by omega))

private lemma existsRCFD_two_binary_odd {a b : ℕ} (ha : Odd a) (hb : Odd b) (ha3 : 3 ≤ a)
    (hb3 : 3 ≤ b) : ExistsRCFD 2 (2 * a) (2 * b) 2 1 := by
  obtain ⟨x, hx⟩ : ∃ x, 2 * a = 6 + 4 * x := by obtain ⟨k, rfl⟩ := ha; exact ⟨k - 1, by omega⟩
  obtain ⟨y, hy⟩ : ∃ y, 2 * b = 6 + 4 * y := by obtain ⟨l, rfl⟩ := hb; exact ⟨l - 1, by omega⟩
  rw [hx, hy]
  have h44 : ExistsRCFD 2 4 4 2 1 := by
    simpa using @existsRCFD_prime_pow_strength_one 2 1 2 2 2 Nat.prime_two
      le_rfl (by decide) (by decide) (by decide) (by decide) (by decide)
  have hrow6 : ∀ x' : ℕ, ExistsRCFD 2 (6 + 4 * x') 6 2 1 := fun x' ↦ by
    induction x' with
    | zero => simpa using existsRCFD_two_six_six_two_one
    | succ x' ih =>
      rw [show 6 + 4 * (x' + 1) = (6 + 4 * x') + 4 by ring]
      exact ExistsRCFD.add_rows ih existsRCFD_two_six_four_two_one.symm
  have hrow4 : ∀ x' : ℕ, ExistsRCFD 2 (6 + 4 * x') 4 2 1 := fun x' ↦ by
    induction x' with
    | zero => simpa using existsRCFD_two_six_four_two_one
    | succ x' ih =>
      rw [show 6 + 4 * (x' + 1) = (6 + 4 * x') + 4 by ring]; exact ExistsRCFD.add_rows ih h44
  clear hx hy
  induction y with
  | zero => simpa using hrow6 x
  | succ y ih =>
    rw [show 6 + 4 * (y + 1) = (6 + 4 * y) + 4 by ring]; exact ExistsRCFD.add_cols ih (hrow4 x)

private lemma prod_primeFactors_factorization_eq {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
  have h := Nat.prod_factorization_pow_eq_self hn
  rwa [Finsupp.prod, Nat.support_factorization] at h

private lemma existsRCFD_prod_primeFactors {k m n q : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hq : 1 ≤ q) (hqm : q ∣ m) (hqn : q ∣ n) (hqk : q ^ k ∣ m * n)
    (hnot : ¬ (k = 2 ∧ q.factorization 2 = 1 ∧ m.factorization 2 = 1 ∧ n.factorization 2 = 1)) :
    ExistsRCFD k m n q 1 := by
  have hq0 : q ≠ 0 := by omega
  have hm0 : m ≠ 0 := by omega
  have hn0 : n ≠ 0 := by omega
  have he_le_m : ∀ p ∈ q.primeFactors, q.factorization p ≤ m.factorization p := fun p hp ↦
    (Nat.factorization_prime_le_iff_dvd hq0 hm0).mpr hqm p (Nat.prime_of_mem_primeFactors hp)
  have he_le_n : ∀ p ∈ q.primeFactors, q.factorization p ≤ n.factorization p := fun p hp ↦
    (Nat.factorization_prime_le_iff_dvd hq0 hn0).mpr hqn p (Nat.prime_of_mem_primeFactors hp)
  have hek_le : ∀ p ∈ q.primeFactors,
      q.factorization p * k ≤ m.factorization p + n.factorization p := fun p hp ↦ by
    have hdvd := (Nat.factorization_prime_le_iff_dvd (pow_ne_zero k hq0)
      (mul_ne_zero hm0 hn0)).mpr hqk p (Nat.prime_of_mem_primeFactors hp)
    rw [Nat.factorization_pow, Nat.factorization_mul hm0 hn0, Finsupp.coe_smul,
      Finsupp.coe_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_comm] at hdvd
    exact hdvd
  suffices hprod : ∀ s : Finset ℕ, s ⊆ q.primeFactors →
      ExistsRCFD k (∏ p ∈ s, p ^ m.factorization p) (∏ p ∈ s, p ^ n.factorization p)
        (∏ p ∈ s, p ^ q.factorization p) 1 by
    have hqprod := hprod q.primeFactors Finset.Subset.rfl
    have hdvd_m : (∏ p ∈ q.primeFactors, p ^ m.factorization p) ∣ m := by
      have hd := Finset.prod_dvd_prod_of_subset q.primeFactors m.primeFactors
        (fun p ↦ p ^ m.factorization p) (Nat.primeFactors_mono hqm hm0)
      rwa [prod_primeFactors_factorization_eq hm0] at hd
    have hdvd_n : (∏ p ∈ q.primeFactors, p ^ n.factorization p) ∣ n := by
      have hd := Finset.prod_dvd_prod_of_subset q.primeFactors n.primeFactors
        (fun p ↦ p ^ n.factorization p) (Nat.primeFactors_mono hqn hn0)
      rwa [prod_primeFactors_factorization_eq hn0] at hd
    obtain ⟨cm, hcm⟩ := hdvd_m; obtain ⟨cn, hcn⟩ := hdvd_n
    have hcm_pos : 1 ≤ cm := Nat.pos_of_ne_zero fun h ↦ by rw [h, mul_zero] at hcm; omega
    have hcn_pos : 1 ≤ cn := Nat.pos_of_ne_zero fun h ↦ by rw [h, mul_zero] at hcn; omega
    rw [prod_primeFactors_factorization_eq hq0] at hqprod
    simpa [← hcm, ← hcn] using ExistsRCFD.blowup hcm_pos hcn_pos hqprod
  intro s hs; classical
  induction s using Finset.induction_on with
  | empty => simpa using existsRCFD_levels_one (m := 1) (n := 1) le_rfl le_rfl hk
  | @insert p s hp_not ih =>
    have hp_mem := hs (Finset.mem_insert_self p s)
    have hp_prime := Nat.prime_of_mem_primeFactors hp_mem
    have hp_rcfd := existsRCFD_prime_pow_strength_one hp_prime
      (Nat.Prime.factorization_pos_of_dvd hp_prime hq0 (Nat.dvd_of_mem_primeFactors hp_mem))
      (he_le_m p hp_mem) (he_le_n p hp_mem) hk (hek_le p hp_mem) fun ⟨h1, h2, h3, h4, h5⟩ ↦ by
        subst h1; exact hnot ⟨h5, h2, h3, h4⟩
    rw [Finset.prod_insert hp_not, Finset.prod_insert hp_not, Finset.prod_insert hp_not]
    exact ExistsRCFD.mul hp_rcfd (ih (Finset.Subset.trans (Finset.subset_insert p s) hs))

/-- Complete characterization of strength-$1$ row-column factorial designs $I_k(m, n, q, 1)$
for `m ≤ n`. -/
theorem existsRCFD_strength_one_iff {k m n q : ℕ} (hmn : m ≤ n) :
    ExistsRCFD k m n q 1 ↔
      1 ≤ k ∧ 1 ≤ m ∧ 1 ≤ q ∧ q ∣ m ∧ q ∣ n ∧ q ^ k ∣ m * n ∧
        (k = 2 → q = 2 → m = 2 → 4 ∣ n) ∧ (k, m, n, q) ≠ (2, 6, 6, 6) := by
  refine ⟨fun h ↦ ?_, fun ⟨hk, hm, hq, hqm, hqn, hqk, h22, h66⟩ ↦ ?_⟩
  · have hadm := ExistsRCFD.isAdmissible h; have htriv := hadm.triviality
    refine ⟨htriv.2.2.2, hadm.pos_rows, hadm.pos_levels, by simpa using htriv.1,
      by simpa using htriv.2.1, htriv.2.2.1, ?_, ?_⟩
    · rintro rfl rfl rfl; exact not_existsRCFD_two_two_odd_mul_two_one h
    · intro heq; rcases Prod.ext_iff.mp heq with ⟨rfl, rfl, rfl, rfl⟩
      exact not_existsRCFD_two_six_six_six_one h
  · have hn : 1 ≤ n := le_trans hm hmn
    rcases (by omega : q = 1 ∨ 2 ≤ q) with rfl | hq2
    · exact existsRCFD_levels_one hm hn hk
    · by_cases h2case : k = 2 ∧ q.factorization 2 = 1 ∧ m.factorization 2 = 1 ∧
          n.factorization 2 = 1
      · rcases h2case with ⟨rfl, hq2v, hm2v, hn2v⟩
        have hq0 : q ≠ 0 := by omega
        have h2q : 2 ∣ q :=
          (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two hq0).mpr (by omega)
        have h4q : ¬ (4 ∣ q) := fun h4 ↦ by
          have hdvd := (Nat.factorization_prime_le_iff_dvd (by decide) hq0).mpr h4 2 Nat.prime_two
          rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.factorization_pow, Finsupp.coe_smul,
            Pi.smul_apply, smul_eq_mul, Nat.Prime.factorization_self Nat.prime_two] at hdvd; omega
        rcases (by omega : q = 2 ∨ q = 6 ∨ 10 ≤ q) with rfl | rfl | hq10
        · have hodd_val : ∀ x : ℕ, x ≠ 0 → 2 ∣ x → x.factorization 2 = 1 →
              ∃ a, x = 2 * a ∧ Odd a := fun x hx0 h2x hxv ↦ by
            obtain ⟨a, rfl⟩ := h2x
            refine ⟨a, rfl, Nat.not_even_iff_odd.mp fun ⟨c, hc⟩ ↦ ?_⟩
            have hle := (Nat.factorization_prime_le_iff_dvd (by decide) hx0).mpr
              (hc ▸ ⟨c, by ring⟩ : 4 ∣ 2 * a) 2 Nat.prime_two
            rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.factorization_pow, Finsupp.coe_smul,
              Pi.smul_apply, smul_eq_mul, Nat.Prime.factorization_self Nat.prime_two] at hle; omega
          obtain ⟨a, rfl, ha_odd⟩ := hodd_val m (by omega) hqm hm2v
          obtain ⟨b, rfl, hb_odd⟩ := hodd_val n (by omega) hqn hn2v
          have ha3 : 3 ≤ a := by
            by_contra ha_lt; obtain rfl : a = 1 := by rcases ha_odd with ⟨t, ht⟩; omega
            obtain ⟨c, hc⟩ := h22 rfl rfl rfl
            exact absurd ⟨c, by omega⟩ (Nat.not_even_iff_odd.mpr hb_odd)
          exact existsRCFD_two_binary_odd ha_odd hb_odd ha3 (by omega)
        · obtain ⟨a, rfl⟩ := hqm; obtain ⟨b, rfl⟩ := hqn
          have hb2 : 2 ≤ b := by
            by_contra hb_lt
            have hb1 : b = 1 := by omega
            have ha1 : a = 1 := by omega
            subst hb1; subst ha1; exact h66 rfl
          simpa using ExistsRCFD.mul_rows_right (by omega : 1 ≤ a) (existsRCFD_two_six_cols hb2)
        · obtain ⟨cm, hcm⟩ := hqm; obtain ⟨cn, hcn⟩ := hqn
          have horth := (LatinSquare.exists_orthogonal_fin_iff q).mpr ⟨by omega, by omega⟩
          simpa [← hcm, ← hcn] using ExistsRCFD.blowup
            (by nlinarith : 1 ≤ cm) (by nlinarith : 1 ≤ cn)
            (existsRCFD_two_of_orthogonal_latinSquare hq horth)
      · exact existsRCFD_prod_primeFactors hk hm hn hq hqm hqn hqk h2case

end Papers.arxiv_2207_02397
