module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rumi Melih Pelen, "Three Weight Ternary
   Linear Codes from Non-Weakly Regular Bent Functions", arXiv:2201.07113 (v1),
   https://arxiv.org/abs/2201.07113. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.Finite.Trace
public import Mathlib.RingTheory.Trace.Basic
public import Papers.arxiv_2201_07113.FastTernaryWalsh
public import Papers.arxiv_2201_07113.NegSubspaceEven

/-!
# Explicit Trinomial Coordinate Models and Trace Forms for $\mathbb{F}_{3^6}$ and $\mathbb{F}_{3^4}$

This module builds computable coordinate realizations and trace-form matrix transports for
`GaloisField 3 6` and `GaloisField 3 4` via irreducible primitive trinomials $X^6 + X^5 + 2$ and
$X^4 + X^3 + 2$ over $\mathbb{F}_3$, supporting the sporadic examples in Section 4
(`\label{SectionConstruction-}`, `main.tex:1091-1120`) of Rumi Melih Pelen, *Three Weight Ternary
Linear Codes from Non-Weakly Regular Bent Functions* (`arXiv:2201.07113v1`).

## Main declarations

- `sporadicPrim6`, `orderOf_sporadicPrim6`: primitive element $\lambda \in \mathbb{F}_{3^6}$
  (root of $X^6 + X^5 + 2$) with multiplicative order $728$.
- `sporadicPrim4`, `orderOf_sporadicPrim4`: primitive element $w \in \mathbb{F}_{3^4}$ (root of
  $X^4 + X^3 + 2$) with multiplicative order $80$.
- `traceLinearForm`, `traceLinearForm_symm`, `traceLinearForm_nondegenerate`: trace bilinear form
  $\mathrm{Tr}_{n}(x \cdot y)$ on `GaloisField 3 n`.
- `traceEquiv6`, `traceMat6`, `traceMat6Inv`, `traceMulEquiv6`, `walsh_trace6_eq_fast` and
  `traceEquiv4`, `traceMat4`, `traceMat4Inv`, `traceMulEquiv4`, `walsh_trace4_eq_fast`:
  matrix-transported fast Walsh evaluation for trace forms on $\mathbb{F}_{3^6}$ and
  $\mathbb{F}_{3^4}$.

## Source correspondence

- Section 4 (`\label{SectionConstruction-}`, `main.tex:1094-1120`): coordinate models and trace
  linear form transport for `sporadicG1` ($\mathbb{F}_{3^6}$) and `sporadicG2`
  ($\mathbb{F}_{3^4}$).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2201_07113

open Finset Polynomial BooleanFunction TauCeti InformationTheory
open scoped BigOperators Matrix

section CoordinateModels

/-- Scoped `Fintype` instance for finite fields `GaloisField p n`. -/
noncomputable scoped instance instFintypeGaloisField (p n : ℕ) [Fact p.Prime] :
    Fintype (GaloisField p n) :=
  Fintype.ofFinite (GaloisField p n)

/-- Scoped `DecidableEq` instance for finite fields `GaloisField p n`. -/
noncomputable scoped instance instDecidableEqGaloisField (p n : ℕ) [Fact p.Prime] :
    DecidableEq (GaloisField p n) :=
  Classical.decEq (GaloisField p n)

/-- Primitive trinomial $X^{m+2} + X^{m+1} + 2$ over $\mathbb{F}_3$ (irreducible for $m \in \{2,
4\}$). -/
noncomputable def trinom3 (m : ℕ) : (ZMod 3)[X] :=
  X ^ (m + 2) + X ^ (m + 1) + C 2

private lemma deg_tail_trinom3 (m : ℕ) :
    (X ^ (m + 1) + C (2 : ZMod 3) : (ZMod 3)[X]).degree < ((m + 2 : ℕ) : WithBot ℕ) := by
  rw [Polynomial.degree_lt_iff_coeff_zero]
  intro k hk
  rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C,
    ite_eq_right (by omega), ite_eq_right (by omega), add_zero]

lemma monic_trinom3 (m : ℕ) : (trinom3 m).Monic := by
  rw [trinom3, add_assoc]
  exact Polynomial.monic_X_pow_add (deg_tail_trinom3 m)

lemma natDegree_trinom3 (m : ℕ) : (trinom3 m).natDegree = m + 2 := by
  rw [trinom3, add_assoc, Polynomial.natDegree_add_eq_left_of_degree_lt]
  · exact Polynomial.natDegree_X_pow (m + 2)
  · rw [Polynomial.degree_X_pow]
    exact deg_tail_trinom3 m

lemma trinom3_ne_one (m : ℕ) : trinom3 m ≠ 1 := by
  intro h
  have hd := congrArg Polynomial.natDegree h
  rw [natDegree_trinom3, Polynomial.natDegree_one] at hd
  omega

private lemma coeff_eq_one_of_monic_deg {d : ℕ} (g : (ZMod 3)[X]) (hg : g.Monic)
    (hd : g.natDegree = d) : g.coeff d = 1 := by
  rw [← hd]; exact hg.leadingCoeff

private lemma monic_deg1_eq (g : (ZMod 3)[X]) (hg : g.Monic) (hd : g.natDegree = 1) :
    g = X + C (g.coeff 0) := by
  ext i
  rw [Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_C]
  rcases eq_or_ne i 0 with rfl | hi0
  · simp
  · rcases eq_or_ne i 1 with rfl | hi1
    · rw [coeff_eq_one_of_monic_deg g hg hd]; simp
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
        ite_eq_right hi1.symm, ite_eq_right hi0, add_zero]

private lemma monic_deg2_eq (g : (ZMod 3)[X]) (hg : g.Monic) (hd : g.natDegree = 2) :
    g = X ^ 2 + C (g.coeff 1) * X + C (g.coeff 0) := by
  ext i
  simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X,
    Polynomial.coeff_C]
  rcases lt_trichotomy i 2 with hi2 | rfl | hi2
  · interval_cases i <;> simp
  · rw [coeff_eq_one_of_monic_deg g hg hd]; simp
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    norm_num

private lemma monic_deg3_eq (g : (ZMod 3)[X]) (hg : g.Monic) (hd : g.natDegree = 3) :
    g = X ^ 3 + C (g.coeff 2) * X ^ 2 + C (g.coeff 1) * X + C (g.coeff 0) := by
  ext i
  simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
  rcases lt_trichotomy i 3 with hi3 | rfl | hi3
  · interval_cases i <;> simp
  · rw [coeff_eq_one_of_monic_deg g hg hd]; simp
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)]
    norm_num

private lemma monic_deg4_eq (g : (ZMod 3)[X]) (hg : g.Monic) (hd : g.natDegree = 4) :
    g = X ^ 4 + C (g.coeff 3) * X ^ 3 + C (g.coeff 2) * X ^ 2 + C (g.coeff 1) * X +
      C (g.coeff 0) := by
  ext i
  simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
  rcases lt_trichotomy i 4 with hi4 | rfl | hi4
  · interval_cases i <;> simp
  · rw [coeff_eq_one_of_monic_deg g hg hd]; simp
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega)]
    norm_num

private lemma mul_deg2_deg2 (a b u v : ZMod 3) :
    (X ^ 2 + C u * X + C v) * (X ^ 2 + C a * X + C b) =
      X ^ 4 + C (u + a) * X ^ 3 + C (v + a * u + b) * X ^ 2 +
        C (a * v + b * u) * X + C (b * v) := by
  simp only [map_add, map_mul]; ring

private lemma mul_deg4_deg2 (a b u v w z : ZMod 3) :
    (X ^ 4 + C u * X ^ 3 + C v * X ^ 2 + C w * X + C z) * (X ^ 2 + C a * X + C b) =
      X ^ 6 + C (u + a) * X ^ 5 + C (v + a * u + b) * X ^ 4 + C (w + a * v + b * u) * X ^ 3 +
        C (z + a * w + b * v) * X ^ 2 + C (a * z + b * w) * X + C (b * z) := by
  simp only [map_add, map_mul]; ring

private lemma mul_deg3_deg3 (a b c u v w : ZMod 3) :
    (X ^ 3 + C u * X ^ 2 + C v * X + C w) * (X ^ 3 + C a * X ^ 2 + C b * X + C c) =
      X ^ 6 + C (u + a) * X ^ 5 + C (v + a * u + b) * X ^ 4 +
        C (w + a * v + b * u + c) * X ^ 3 + C (a * w + b * v + c * u) * X ^ 2 +
        C (b * w + c * v) * X + C (c * w) := by
  simp only [map_add, map_mul]; ring

/-- `X^6 + X^5 + 2` is irreducible over `ZMod 3`. -/
theorem irreducible_trinom6 : Irreducible (trinom3 4) := by
  rw [(monic_trinom3 4).irreducible_iff_natDegree']
  refine ⟨trinom3_ne_one 4, fun f g hf hg hmul hdeg ↦ ?_⟩
  have hsum : f.natDegree + g.natDegree = 6 := by
    rw [← hf.natDegree_mul hg, hmul, natDegree_trinom3]
  rw [natDegree_trinom3] at hdeg
  simp only [Finset.mem_Ioc] at hdeg
  have hg_pos : g.natDegree = 1 ∨ g.natDegree = 2 ∨ g.natDegree = 3 := by omega
  rcases hg_pos with hg1 | hg2 | hg3
  · have hdiv : g ∣ trinom3 4 := ⟨f, by rw [← hmul, mul_comm]⟩
    rw [monic_deg1_eq g hg hg1] at hdiv
    have hroot : (trinom3 4).IsRoot (-g.coeff 0) :=
      Polynomial.dvd_iff_isRoot.mp (by simpa [sub_neg_eq_add] using hdiv)
    simp only [Polynomial.IsRoot.def, trinom3, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C] at hroot
    have hc : g.coeff 0 = 0 ∨ g.coeff 0 = 1 ∨ g.coeff 0 = 2 := by
      have hlt : (g.coeff 0).val < 3 := ZMod.val_lt _
      have hval : ((g.coeff 0).val : ZMod 3) = g.coeff 0 := ZMod.natCast_zmod_val _
      rw [← hval]
      interval_cases (g.coeff 0).val <;> simp
    rcases hc with h0 | h0 | h0 <;> rw [h0] at hroot <;> revert hroot <;> decide
  · have hf4 : f.natDegree = 4 := by omega
    rw [monic_deg4_eq f hf hf4, monic_deg2_eq g hg hg2, mul_deg4_deg2] at hmul
    set a := g.coeff 1; set b := g.coeff 0
    set u := f.coeff 3; set v := f.coeff 2; set w := f.coeff 1; set z := f.coeff 0
    have hcoeff (k : ℕ) : (X ^ 6 + C (u + a) * X ^ 5 + C (v + a * u + b) * X ^ 4 +
        C (w + a * v + b * u) * X ^ 3 + C (z + a * w + b * v) * X ^ 2 +
        C (a * z + b * w) * X + C (b * z)).coeff k = (trinom3 4).coeff k :=
      congrArg (fun p : (ZMod 3)[X] ↦ p.coeff k) hmul
    simp only [trinom3, Polynomial.coeff_add, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C] at hcoeff
    have hc5 := hcoeff 5; have hc4 := hcoeff 4; have hc3 := hcoeff 3
    have hc2 := hcoeff 2; have hc1 := hcoeff 1; have hc0 := hcoeff 0
    norm_num at hc5 hc4 hc3 hc2 hc1 hc0
    have hchk : ∀ a' b' u' v' w' z' : ZMod 3,
        u' + a' = 1 → v' + a' * u' + b' = 0 → w' + a' * v' + b' * u' = 0 →
        z' + a' * w' + b' * v' = 0 → a' * z' + b' * w' = 0 → b' * z' = 2 → False := by
      intro a' b' u' v' w' z' h5 h4 h3 h2 h1 h0
      have hu : u' = 1 - a' := eq_sub_of_add_eq h5
      have hv : v' = -a' * u' - b' := by linear_combination h4
      have hw : w' = -a' * v' - b' * u' := by linear_combination h3
      have hz : z' = -a' * w' - b' * v' := by linear_combination h2
      subst hu hv hw hz
      revert h1 h0
      fin_cases a' <;> fin_cases b' <;> decide
    exact hchk a b u v w z hc5 hc4 hc3 hc2 hc1 hc0
  · have hf3 : f.natDegree = 3 := by omega
    rw [monic_deg3_eq f hf hf3, monic_deg3_eq g hg hg3, mul_deg3_deg3] at hmul
    set a := g.coeff 2; set b := g.coeff 1; set c := g.coeff 0
    set u := f.coeff 2; set v := f.coeff 1; set w := f.coeff 0
    have hcoeff (k : ℕ) := congrArg (fun p : (ZMod 3)[X] ↦ p.coeff k) hmul
    simp only [trinom3, Polynomial.coeff_add, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C] at hcoeff
    have hc5 := hcoeff 5; have hc4 := hcoeff 4; have hc3 := hcoeff 3
    have hc2 := hcoeff 2; have hc1 := hcoeff 1; have hc0 := hcoeff 0
    norm_num at hc5 hc4 hc3 hc2 hc1 hc0
    have hchk : ∀ a' b' c' u' v' w' : ZMod 3,
        u' + a' = 1 → v' + a' * u' + b' = 0 → w' + a' * v' + b' * u' + c' = 0 →
        a' * w' + b' * v' + c' * u' = 0 → b' * w' + c' * v' = 0 → c' * w' = 2 → False := by
      intro a' b' c' u' v' w' h5 h4 h3 h2 h1 h0
      have hu : u' = 1 - a' := eq_sub_of_add_eq h5
      have hv : v' = -a' * u' - b' := by linear_combination h4
      have hw : w' = -a' * v' - b' * u' - c' := by linear_combination h3
      subst hu hv hw
      revert h2 h1 h0
      fin_cases a' <;> fin_cases b' <;> fin_cases c' <;> decide
    exact hchk a b c u v w hc5 hc4 hc3 hc2 hc1 hc0

/-- `X^4 + X^3 + 2` is irreducible over `ZMod 3`. -/
theorem irreducible_trinom4 : Irreducible (trinom3 2) := by
  rw [(monic_trinom3 2).irreducible_iff_natDegree']
  refine ⟨trinom3_ne_one 2, fun f g hf hg hmul hdeg ↦ ?_⟩
  have hsum : f.natDegree + g.natDegree = 4 := by
    rw [← hf.natDegree_mul hg, hmul, natDegree_trinom3]
  rw [natDegree_trinom3] at hdeg
  simp only [Finset.mem_Ioc] at hdeg
  have hg_pos : g.natDegree = 1 ∨ g.natDegree = 2 := by omega
  rcases hg_pos with hg1 | hg2
  · have hdiv : g ∣ trinom3 2 := ⟨f, by rw [← hmul, mul_comm]⟩
    rw [monic_deg1_eq g hg hg1] at hdiv
    have hroot : (trinom3 2).IsRoot (-g.coeff 0) :=
      Polynomial.dvd_iff_isRoot.mp (by simpa [sub_neg_eq_add] using hdiv)
    simp only [Polynomial.IsRoot.def, trinom3, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C] at hroot
    have hc : g.coeff 0 = 0 ∨ g.coeff 0 = 1 ∨ g.coeff 0 = 2 := by
      have hlt : (g.coeff 0).val < 3 := ZMod.val_lt _
      have hval : ((g.coeff 0).val : ZMod 3) = g.coeff 0 := ZMod.natCast_zmod_val _
      rw [← hval]
      interval_cases (g.coeff 0).val <;> simp
    rcases hc with h0 | h0 | h0 <;> rw [h0] at hroot <;> revert hroot <;> decide
  · have hf2 : f.natDegree = 2 := by omega
    rw [monic_deg2_eq f hf hf2, monic_deg2_eq g hg hg2, mul_deg2_deg2] at hmul
    set a := g.coeff 1; set b := g.coeff 0; set u := f.coeff 1; set v := f.coeff 0
    have hcoeff (k : ℕ) := congrArg (fun p : (ZMod 3)[X] ↦ p.coeff k) hmul
    have hc3 := hcoeff 3; have hc2 := hcoeff 2; have hc1 := hcoeff 1; have hc0 := hcoeff 0
    simp only [trinom3, Polynomial.coeff_add, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C] at hc3 hc2 hc1 hc0
    norm_num at hc3 hc2 hc1 hc0
    have hchk : ∀ a' b' u' v' : ZMod 3,
        u' + a' = 1 → v' + a' * u' + b' = 0 → a' * v' + b' * u' = 0 → b' * v' = 2 → False := by
      intro a' b' u' v' h3 h2 h1 h0
      have hu : u' = 1 - a' := eq_sub_of_add_eq h3
      have hv : v' = -a' * u' - b' := by linear_combination h2
      subst hu hv
      revert h1 h0; fin_cases a' <;> fin_cases b' <;> decide
    exact hchk a b u v hc3 hc2 hc1 hc0

/-- Power basis of `AdjoinRoot (trinom3 m)` over `ZMod 3` indexed by `Fin (m + 2)`. -/
noncomputable def trinomBasis (m : ℕ) :
    Module.Basis (Fin (m + 2)) (ZMod 3) (AdjoinRoot (trinom3 m)) :=
  (AdjoinRoot.powerBasis' (monic_trinom3 m)).basis.reindex (finCongr (natDegree_trinom3 m))

private lemma trinomBasis_apply (m : ℕ) (i : Fin (m + 2)) :
    trinomBasis m i = AdjoinRoot.root (trinom3 m) ^ i.val := by
  simp [trinomBasis, Module.Basis.reindex_apply,
    (AdjoinRoot.powerBasis' (monic_trinom3 m)).basis_eq_pow]
  rfl

/-- Linear isomorphism identifying `AdjoinRoot (trinom3 m)` with `Fin (m + 2) → ZMod 3`. -/
noncomputable def coordEquiv (m : ℕ) :
    AdjoinRoot (trinom3 m) ≃ₗ[ZMod 3] (Fin (m + 2) → ZMod 3) :=
  (trinomBasis m).equivFun

lemma coordEquiv_symm (m : ℕ) (v : Fin (m + 2) → ZMod 3) :
    (coordEquiv m).symm v = ∑ i : Fin (m + 2), v i • AdjoinRoot.root (trinom3 m) ^ i.val := by
  rw [coordEquiv, Module.Basis.equivFun_symm_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [trinomBasis_apply]

lemma natCard_trinom3 (m : ℕ) :
    Nat.card (AdjoinRoot (trinom3 m)) = 3 ^ (m + 2) := by
  rw [Nat.card_congr (coordEquiv m).toEquiv, Nat.card_eq_fintype_card, Fintype.card_fun,
    ZMod.card, Fintype.card_fin]

/-- Algebra equivalence `AdjoinRoot (X^6 + X^5 + 2) ≃ₐ[ZMod 3] GaloisField 3 6`. -/
noncomputable def equivGF36 : AdjoinRoot (trinom3 4) ≃ₐ[ZMod 3] GaloisField 3 6 :=
  let _ : Fact (Irreducible (trinom3 4)) := ⟨irreducible_trinom6⟩
  GaloisField.algEquivGaloisField 3 6 (natCard_trinom3 4)

/-- Algebra equivalence `AdjoinRoot (X^4 + X^3 + 2) ≃ₐ[ZMod 3] GaloisField 3 4`. -/
noncomputable def equivGF34 : AdjoinRoot (trinom3 2) ≃ₐ[ZMod 3] GaloisField 3 4 :=
  let _ : Fact (Irreducible (trinom3 2)) := ⟨irreducible_trinom4⟩
  GaloisField.algEquivGaloisField 3 4 (natCard_trinom3 2)

/-- Explicit computable $\mathbb{F}_3$-polynomial multiplication by $X$ modulo
$X^{m+2} + X^{m+1} + 2$ on coordinate vectors `Fin (m + 2) → ZMod 3`. -/
def polyMulStep {m : ℕ} (v : Fin (m + 2) → ZMod 3) : Fin (m + 2) → ZMod 3 :=
  fun i ↦
    (if i.val = 0 then v ⟨m + 1, by omega⟩ else v ⟨i.val - 1, by omega⟩) +
      (if i.val = m + 1 then 2 * v ⟨m + 1, by omega⟩ else 0)

private lemma coordEquiv_mul_root (m : ℕ) (v : Fin (m + 2) → ZMod 3) :
    coordEquiv m ((coordEquiv m).symm v * AdjoinRoot.root (trinom3 m)) = polyMulStep v := by
  have hroot_rel : AdjoinRoot.root (trinom3 m) ^ (m + 2) =
      -(AdjoinRoot.root (trinom3 m) ^ (m + 1) + 2) := by
    have h0 := AdjoinRoot.eval₂_root (trinom3 m)
    change Polynomial.eval₂ (AdjoinRoot.of (trinom3 m)) (AdjoinRoot.root (trinom3 m))
      (X ^ (m + 2) + X ^ (m + 1) + C 2) = 0 at h0
    rw [Polynomial.eval₂_add, Polynomial.eval₂_add, Polynomial.eval₂_X_pow,
      Polynomial.eval₂_X_pow, Polynomial.eval₂_C] at h0
    have h2 : (AdjoinRoot.of (trinom3 m)) 2 = 2 := map_ofNat _ 2
    rw [h2] at h0
    exact eq_neg_of_add_eq_zero_left (by linear_combination h0)
  have hmul : (coordEquiv m).symm v * AdjoinRoot.root (trinom3 m) =
      (coordEquiv m).symm (polyMulStep v) := by
    rw [coordEquiv_symm, Finset.sum_mul, coordEquiv_symm]
    have hstep (i : Fin (m + 2)) :
        (v i • AdjoinRoot.root (trinom3 m) ^ i.val) * AdjoinRoot.root (trinom3 m) =
          v i • AdjoinRoot.root (trinom3 m) ^ (i.val + 1) := by
      rw [Algebra.smul_mul_assoc, ← pow_succ]
    simp_rw [hstep]
    rw [Fin.sum_univ_castSucc]
    have hlast : v (Fin.last (m + 1)) • AdjoinRoot.root (trinom3 m) ^ (Fin.last (m + 1)).val.succ =
        v ⟨m + 1, by omega⟩ • 1 +
          (2 * v ⟨m + 1, by omega⟩) • AdjoinRoot.root (trinom3 m) ^ (m + 1) := by
      change v ⟨m + 1, by omega⟩ • AdjoinRoot.root (trinom3 m) ^ (m + 2) = _
      rw [hroot_rel, smul_neg, smul_add, neg_add]
      have h2sm : (v ⟨m + 1, by omega⟩ : ZMod 3) • (2 : AdjoinRoot (trinom3 m)) =
          v ⟨m + 1, by omega⟩ • (-1 : AdjoinRoot (trinom3 m)) := by
        have h3 : (3 : AdjoinRoot (trinom3 m)) = 0 := by
          rw [← map_ofNat (AdjoinRoot.of (trinom3 m)) 3, show (3 : ZMod 3) = 0 from rfl, map_zero]
        have h21 : (2 : AdjoinRoot (trinom3 m)) = -1 := by linear_combination h3
        rw [h21]
      have hm1 : -(v ⟨m + 1, by omega⟩ • AdjoinRoot.root (trinom3 m) ^ (m + 1)) =
          (2 * v ⟨m + 1, by omega⟩) • AdjoinRoot.root (trinom3 m) ^ (m + 1) := by
        have h23 : (2 : ZMod 3) = -1 := by decide
        rw [h23, neg_one_mul, neg_smul]
      rw [h2sm, smul_neg, neg_neg, hm1, add_comm]
    rw [hlast]
    have hsplit_rhs : ∑ i : Fin (m + 2), polyMulStep v i • AdjoinRoot.root (trinom3 m) ^ i.val =
        polyMulStep v 0 • (1 : AdjoinRoot (trinom3 m)) +
          ∑ j : Fin (m + 1), polyMulStep v j.succ •
            AdjoinRoot.root (trinom3 m) ^ (j.val + 1) := by
      rw [Fin.sum_univ_succ]
      simp [Fin.val_succ, pow_zero]
    rw [hsplit_rhs]
    have hhead : polyMulStep v 0 = v ⟨m + 1, by omega⟩ := by
      simp [polyMulStep]
    have htail : ∑ j : Fin (m + 1),
          polyMulStep v j.succ • AdjoinRoot.root (trinom3 m) ^ (j.val + 1) =
        ∑ i : Fin (m + 1), v i.castSucc • AdjoinRoot.root (trinom3 m) ^ (i.val + 1) +
          (2 * v ⟨m + 1, by omega⟩) • AdjoinRoot.root (trinom3 m) ^ (m + 1) := by
      rw [Fin.sum_univ_castSucc (n := m)]
      have hbody : ∑ i : Fin m,
            polyMulStep v i.castSucc.succ • AdjoinRoot.root (trinom3 m) ^ (i.val + 1) =
          ∑ i : Fin m, v i.castSucc.castSucc • AdjoinRoot.root (trinom3 m) ^ (i.val + 1) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hp : polyMulStep v i.castSucc.succ = v i.castSucc.castSucc := by
          dsimp only [polyMulStep, Fin.val_castSucc, Fin.val_succ]
          rw [ite_eq_right (by omega), ite_eq_right (by omega), add_zero]
          rfl
        rw [hp]
      have hlast_r : polyMulStep v (Fin.last m).succ •
            AdjoinRoot.root (trinom3 m) ^ ((Fin.last m).val + 1) =
          v (Fin.last m).castSucc • AdjoinRoot.root (trinom3 m) ^ ((Fin.last m).val + 1) +
            (2 * v ⟨m + 1, by omega⟩) • AdjoinRoot.root (trinom3 m) ^ (m + 1) := by
        have hp : polyMulStep v (Fin.last m).succ =
            v (Fin.last m).castSucc + 2 * v ⟨m + 1, by omega⟩ := by
          simp [polyMulStep, Fin.last]
        rw [hp, add_smul]
        simp [Fin.last]
      have hlhs : ∑ j : Fin (m + 1),
            polyMulStep v j.succ • AdjoinRoot.root (trinom3 m) ^ (j.val + 1) =
          ∑ i : Fin m, polyMulStep v i.castSucc.succ • AdjoinRoot.root (trinom3 m) ^ (i.val + 1) +
            polyMulStep v (Fin.last m).succ •
              AdjoinRoot.root (trinom3 m) ^ ((Fin.last m).val + 1) :=
        Fin.sum_univ_castSucc _
      have hrhs_i : ∑ i : Fin (m + 1),
            v i.castSucc • AdjoinRoot.root (trinom3 m) ^ (i.val + 1) =
          ∑ i : Fin m, v i.castSucc.castSucc • AdjoinRoot.root (trinom3 m) ^ (i.val + 1) +
            v (Fin.last m).castSucc • AdjoinRoot.root (trinom3 m) ^ ((Fin.last m).val + 1) :=
        Fin.sum_univ_castSucc _
      have hbody' : ∑ i : Fin m,
            polyMulStep v i.castSucc.succ • AdjoinRoot.root (trinom3 m) ^ (i.val + 1) =
          ∑ i : Fin m, v i.castSucc.castSucc • AdjoinRoot.root (trinom3 m) ^ (i.val + 1) :=
        hbody
      change ∑ i : Fin m, polyMulStep v i.castSucc.succ •
            AdjoinRoot.root (trinom3 m) ^ (i.val + 1) +
          polyMulStep v (Fin.last m).succ •
            AdjoinRoot.root (trinom3 m) ^ ((Fin.last m).val + 1) =
        ∑ i : Fin (m + 1), v i.castSucc • AdjoinRoot.root (trinom3 m) ^ (i.val + 1) +
          (2 * v ⟨m + 1, by omega⟩) • AdjoinRoot.root (trinom3 m) ^ (m + 1)
      have hrhs_i' : ∑ i : Fin (m + 1), v i.castSucc • AdjoinRoot.root (trinom3 m) ^ (i.val + 1) =
          ∑ i : Fin m, v i.castSucc.castSucc • AdjoinRoot.root (trinom3 m) ^ (i.val + 1) +
            v (Fin.last m).castSucc • AdjoinRoot.root (trinom3 m) ^ ((Fin.last m).val + 1) := by
        simpa using Fin.sum_univ_castSucc (n := m)
          (fun i : Fin (m + 1) ↦ v i.castSucc • AdjoinRoot.root (trinom3 m) ^ (i.val + 1))
      rw [hbody', hlast_r, ← add_assoc, ← hrhs_i']
    rw [hhead, htail]
    have hsum_cast :
        ∑ i : Fin (m + 1), v i.castSucc • AdjoinRoot.root (trinom3 m) ^ (i.castSucc.val + 1) =
          ∑ i : Fin (m + 1), v i.castSucc • AdjoinRoot.root (trinom3 m) ^ (i.val + 1) :=
      Finset.sum_congr rfl fun i _ ↦ rfl
    rw [hsum_cast]
    abel
  rw [hmul, LinearEquiv.apply_symm_apply]

/-- Computable multiplication in `(Fin (m + 2) → ZMod 3)` transported from
`AdjoinRoot (trinom3 m)`. -/
def polyMulVec {m : ℕ} (a b : Fin (m + 2) → ZMod 3) : Fin (m + 2) → ZMod 3 :=
  (Finset.univ : Finset (Fin (m + 2))).sum fun k ↦ b k • (polyMulStep^[k.val] a)

lemma coordEquiv_mul (m : ℕ) (a b : Fin (m + 2) → ZMod 3) :
    coordEquiv m ((coordEquiv m).symm a * (coordEquiv m).symm b) = polyMulVec a b := by
  have hpow (k : ℕ) :
      coordEquiv m ((coordEquiv m).symm a * AdjoinRoot.root (trinom3 m) ^ k) =
        polyMulStep^[k] a := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← mul_assoc, Function.iterate_succ_apply']
      have h' := coordEquiv_mul_root m (polyMulStep^[k] a)
      have hsymm : (coordEquiv m).symm (polyMulStep^[k] a) =
          (coordEquiv m).symm a * AdjoinRoot.root (trinom3 m) ^ k := by
        rw [← ih, LinearEquiv.symm_apply_apply]
      rwa [hsymm] at h'
  conv_lhs =>
    arg 2; arg 2; rw [coordEquiv_symm]
  rw [Finset.mul_sum, map_sum, polyMulVec]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Algebra.mul_smul_comm, map_smul, hpow k.val]

lemma coordEquiv_symm_mul (m : ℕ) (a b : Fin (m + 2) → ZMod 3) :
    (coordEquiv m).symm a * (coordEquiv m).symm b = (coordEquiv m).symm (polyMulVec a b) := by
  rw [← coordEquiv_mul m a b, LinearEquiv.symm_apply_apply]

/-- Fast computable multiplication in `Fin 6 → ZMod 3` modulo $X^6 + X^5 + 2$ using direct
coordinate formulas (no `Finset.sum` overhead in kernel reduction). -/
def mulVec6 (a b : Fin 6 → ZMod 3) : Fin 6 → ZMod 3 :=
  let a1 := polyMulStep a
  let a2 := polyMulStep a1
  let a3 := polyMulStep a2
  let a4 := polyMulStep a3
  let a5 := polyMulStep a4
  fun i ↦ b 0 * a i + b 1 * a1 i + b 2 * a2 i + b 3 * a3 i + b 4 * a4 i + b 5 * a5 i

/-- Fast computable multiplication in `Fin 4 → ZMod 3` modulo $X^4 + X^3 + 2$. -/
def mulVec4 (a b : Fin 4 → ZMod 3) : Fin 4 → ZMod 3 :=
  let a1 := polyMulStep a
  let a2 := polyMulStep a1
  let a3 := polyMulStep a2
  fun i ↦ b 0 * a i + b 1 * a1 i + b 2 * a2 i + b 3 * a3 i

lemma mulVec6_eq_polyMulVec (a b : Fin 6 → ZMod 3) : mulVec6 a b = polyMulVec a b := by
  ext i
  dsimp only [mulVec6, polyMulVec]
  rw [Finset.sum_apply, Fin.sum_univ_six]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Function.iterate_zero,
    Function.iterate_succ, Function.comp_apply, id_eq, Pi.smul_apply, smul_eq_mul]
  rfl

lemma mulVec4_eq_polyMulVec (a b : Fin 4 → ZMod 3) : mulVec4 a b = polyMulVec a b := by
  ext i
  dsimp only [mulVec4, polyMulVec]
  rw [Finset.sum_apply, Fin.sum_univ_four]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Function.iterate_zero,
    Function.iterate_succ, Function.comp_apply, id_eq, Pi.smul_apply, smul_eq_mul]
  rfl

/-- Concrete `ZMod 3` 6-vector representation (avoids function closures during iterated
exponentiation / `decide`). -/
structure Vec6 where
  /-- Coordinate $0$. -/
  c0 : ZMod 3
  /-- Coordinate $1$. -/
  c1 : ZMod 3
  /-- Coordinate $2$. -/
  c2 : ZMod 3
  /-- Coordinate $3$. -/
  c3 : ZMod 3
  /-- Coordinate $4$. -/
  c4 : ZMod 3
  /-- Coordinate $5$. -/
  c5 : ZMod 3
  deriving DecidableEq

/-- Concrete `ZMod 3` 4-vector representation. -/
structure Vec4 where
  /-- Coordinate $0$. -/
  c0 : ZMod 3
  /-- Coordinate $1$. -/
  c1 : ZMod 3
  /-- Coordinate $2$. -/
  c2 : ZMod 3
  /-- Coordinate $3$. -/
  c3 : ZMod 3
  deriving DecidableEq

/-- Convert `Vec6` to `Fin 6 → ZMod 3`. -/
def Vec6.toFun (v : Vec6) : Fin 6 → ZMod 3
  | 0 => v.c0
  | 1 => v.c1
  | 2 => v.c2
  | 3 => v.c3
  | 4 => v.c4
  | 5 => v.c5

/-- Convert `Vec4` to `Fin 4 → ZMod 3`. -/
def Vec4.toFun (v : Vec4) : Fin 4 → ZMod 3
  | 0 => v.c0
  | 1 => v.c1
  | 2 => v.c2
  | 3 => v.c3

/-- Convert `Fin 6 → ZMod 3` to `Vec6`. -/
def vec6OfFun (v : Fin 6 → ZMod 3) : Vec6 :=
  ⟨v 0, v 1, v 2, v 3, v 4, v 5⟩

/-- Convert `Fin 4 → ZMod 3` to `Vec4`. -/
def vec4OfFun (v : Fin 4 → ZMod 3) : Vec4 :=
  ⟨v 0, v 1, v 2, v 3⟩

lemma Vec6.toFun_vec6OfFun (v : Fin 6 → ZMod 3) : (vec6OfFun v).toFun = v := by
  ext i; fin_cases i <;> rfl

lemma Vec4.toFun_vec4OfFun (v : Fin 4 → ZMod 3) : (vec4OfFun v).toFun = v := by
  ext i; fin_cases i <;> rfl

lemma Vec6.toFun_coords (v : Vec6) :
    v.toFun 0 = v.c0 ∧ v.toFun 1 = v.c1 ∧ v.toFun 2 = v.c2 ∧
      v.toFun 3 = v.c3 ∧ v.toFun 4 = v.c4 ∧ v.toFun 5 = v.c5 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

lemma Vec4.toFun_coords (v : Vec4) :
    v.toFun 0 = v.c0 ∧ v.toFun 1 = v.c1 ∧ v.toFun 2 = v.c2 ∧ v.toFun 3 = v.c3 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Step-shift multiplication by $X$ mod $X^6 + X^5 + 2$ on `Vec6`. -/
def Vec6.step (v : Vec6) : Vec6 :=
  ⟨v.c5, v.c0, v.c1, v.c2, v.c3, v.c4 + 2 * v.c5⟩

/-- Step-shift multiplication by $X$ mod $X^4 + X^3 + 2$ on `Vec4`. -/
def Vec4.step (v : Vec4) : Vec4 :=
  ⟨v.c3, v.c0, v.c1, v.c2 + 2 * v.c3⟩

/-- Addition of `Vec6`. -/
def Vec6.add (a b : Vec6) : Vec6 :=
  ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2, a.c3 + b.c3, a.c4 + b.c4, a.c5 + b.c5⟩

/-- Scalar multiplication of `Vec6`. -/
def Vec6.smul (k : ZMod 3) (a : Vec6) : Vec6 :=
  ⟨k * a.c0, k * a.c1, k * a.c2, k * a.c3, k * a.c4, k * a.c5⟩

/-- Fast multiplication of `Vec6` mod $X^6 + X^5 + 2$. -/
def Vec6.mul (a b : Vec6) : Vec6 :=
  let a1 := a.step
  let a2 := a1.step
  let a3 := a2.step
  let a4 := a3.step
  let a5 := a4.step
  Vec6.add (Vec6.smul b.c0 a)
    (Vec6.add (Vec6.smul b.c1 a1)
      (Vec6.add (Vec6.smul b.c2 a2)
        (Vec6.add (Vec6.smul b.c3 a3)
          (Vec6.add (Vec6.smul b.c4 a4) (Vec6.smul b.c5 a5)))))

/-- Addition of `Vec4`. -/
def Vec4.add (a b : Vec4) : Vec4 :=
  ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2, a.c3 + b.c3⟩

/-- Scalar multiplication of `Vec4`. -/
def Vec4.smul (k : ZMod 3) (a : Vec4) : Vec4 :=
  ⟨k * a.c0, k * a.c1, k * a.c2, k * a.c3⟩

/-- Fast multiplication of `Vec4` mod $X^4 + X^3 + 2$. -/
def Vec4.mul (a b : Vec4) : Vec4 :=
  let a1 := a.step
  let a2 := a1.step
  let a3 := a2.step
  Vec4.add (Vec4.smul b.c0 a)
    (Vec4.add (Vec4.smul b.c1 a1)
      (Vec4.add (Vec4.smul b.c2 a2) (Vec4.smul b.c3 a3)))

private lemma vec6_step_toFun (v : Vec6) : v.step.toFun = polyMulStep v.toFun := by
  ext i; fin_cases i <;> simp [Vec6.step, Vec6.toFun, polyMulStep]

private lemma vec4_step_toFun (v : Vec4) : v.step.toFun = polyMulStep v.toFun := by
  ext i; fin_cases i <;> simp [Vec4.step, Vec4.toFun, polyMulStep]

lemma Vec6.mul_toFun (a b : Vec6) : (a.mul b).toFun = mulVec6 a.toFun b.toFun := by
  ext i
  have h1 : polyMulStep a.toFun = a.step.toFun := (vec6_step_toFun a).symm
  have h2 : polyMulStep a.step.toFun = a.step.step.toFun := (vec6_step_toFun a.step).symm
  have h3 : polyMulStep a.step.step.toFun = a.step.step.step.toFun :=
    (vec6_step_toFun a.step.step).symm
  have h4 : polyMulStep a.step.step.step.toFun = a.step.step.step.step.toFun :=
    (vec6_step_toFun a.step.step.step).symm
  have h5 : polyMulStep a.step.step.step.step.toFun = a.step.step.step.step.step.toFun :=
    (vec6_step_toFun a.step.step.step.step).symm
  dsimp only [mulVec6]
  rw [h1, h2, h3, h4, h5]
  fin_cases i <;> simp only [Vec6.mul, Vec6.add, Vec6.smul, Vec6.toFun] <;> ring

lemma Vec4.mul_toFun (a b : Vec4) : (a.mul b).toFun = mulVec4 a.toFun b.toFun := by
  ext i
  have h1 : polyMulStep a.toFun = a.step.toFun := (vec4_step_toFun a).symm
  have h2 : polyMulStep a.step.toFun = a.step.step.toFun := (vec4_step_toFun a.step).symm
  have h3 : polyMulStep a.step.step.toFun = a.step.step.step.toFun :=
    (vec4_step_toFun a.step.step).symm
  dsimp only [mulVec4]
  rw [h1, h2, h3]
  fin_cases i <;> simp only [Vec4.mul, Vec4.add, Vec4.smul, Vec4.toFun] <;> ring

lemma coordEquiv_one (m : ℕ) :
    coordEquiv m (1 : AdjoinRoot (trinom3 m)) = fun i ↦ if i.val = 0 then 1 else 0 := by
  have h1 : (1 : AdjoinRoot (trinom3 m)) =
      (coordEquiv m).symm (fun i ↦ if i.val = 0 then 1 else 0) := by
    rw [coordEquiv_symm, Fin.sum_univ_succ]
    simp [pow_zero, Fin.val_succ]
  conv_lhs => rw [h1]
  rw [LinearEquiv.apply_symm_apply]

lemma coordEquiv_root (m : ℕ) :
    coordEquiv m (AdjoinRoot.root (trinom3 m)) = Pi.single (1 : Fin (m + 2)) (1 : ZMod 3) := by
  have h1 : AdjoinRoot.root (trinom3 m) =
      (coordEquiv m).symm (Pi.single (1 : Fin (m + 2)) (1 : ZMod 3)) := by
    rw [coordEquiv_symm, Finset.sum_eq_single (1 : Fin (m + 2))]
    · simp [pow_one]
    · intro j _ hj; simp [hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  conv_lhs => rw [h1]
  exact LinearEquiv.apply_symm_apply _ _

/-- Binary-squaring exponentiation in `Vec6`. -/
def Vec6.powBits (a : Vec6) : List Bool → Vec6
  | [] => ⟨1, 0, 0, 0, 0, 0⟩
  | b :: bs =>
    let sq := Vec6.powBits (a.mul a) bs
    if b then a.mul sq else sq

/-- Binary-squaring exponentiation in `Vec4`. -/
def Vec4.powBits (a : Vec4) : List Bool → Vec4
  | [] => ⟨1, 0, 0, 0⟩
  | b :: bs =>
    let sq := Vec4.powBits (a.mul a) bs
    if b then a.mul sq else sq

/-- Evaluation value of a LSB-first bit list. -/
def bitsVal : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsVal bs

lemma coordEquiv6_powBits (bs : List Bool) (a : Vec6) :
    coordEquiv 4 ((coordEquiv 4).symm a.toFun ^ bitsVal bs) = (a.powBits bs).toFun := by
  induction bs generalizing a with
  | nil =>
    rw [bitsVal, pow_zero, Vec6.powBits, coordEquiv_one]
    ext i; fin_cases i <;> rfl
  | cons b bs ih =>
    have ih' := ih (a.mul a)
    rw [Vec6.mul_toFun, mulVec6_eq_polyMulVec, ← coordEquiv_symm_mul 4] at ih'
    rw [bitsVal, Vec6.powBits, pow_add, pow_mul, pow_two]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, pow_zero, one_mul]
      exact ih'
    · simp only [↓reduceIte, pow_one, Vec6.mul_toFun, mulVec6_eq_polyMulVec]
      rw [← LinearEquiv.symm_apply_apply (coordEquiv 4) (((coordEquiv 4).symm a.toFun *
        (coordEquiv 4).symm a.toFun) ^ bitsVal bs), ih', coordEquiv_mul]

lemma coordEquiv4_powBits (bs : List Bool) (a : Vec4) :
    coordEquiv 2 ((coordEquiv 2).symm a.toFun ^ bitsVal bs) = (a.powBits bs).toFun := by
  induction bs generalizing a with
  | nil =>
    rw [bitsVal, pow_zero, Vec4.powBits, coordEquiv_one]
    ext i; fin_cases i <;> rfl
  | cons b bs ih =>
    have ih' := ih (a.mul a)
    rw [Vec4.mul_toFun, mulVec4_eq_polyMulVec, ← coordEquiv_symm_mul 2] at ih'
    rw [bitsVal, Vec4.powBits, pow_add, pow_mul, pow_two]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, pow_zero, one_mul]
      exact ih'
    · simp only [↓reduceIte, pow_one, Vec4.mul_toFun, mulVec4_eq_polyMulVec]
      rw [← LinearEquiv.symm_apply_apply (coordEquiv 2) (((coordEquiv 2).symm a.toFun *
        (coordEquiv 2).symm a.toFun) ^ bitsVal bs), ih', coordEquiv_mul]

/-- Computable Frobenius step $v \mapsto v^3$ in `(Fin (m + 2) → ZMod 3)`. -/
def frobStepVec {m : ℕ} (v : Fin (m + 2) → ZMod 3) : Fin (m + 2) → ZMod 3 :=
  polyMulVec (polyMulVec v v) v

/-- Linearized Frobenius step $v \mapsto v^3$ in `Vec6` (exact $\mathbb{F}_3$-linear map). -/
def Vec6.frob (v : Vec6) : Vec6 :=
  ⟨v.c0 + v.c2 + 2 * v.c3 + 2 * v.c4 + v.c5,
   v.c3 + 2 * v.c4 + v.c5,
   2 * v.c3 + v.c4,
   v.c1 + v.c3 + 2 * v.c4 + 2 * v.c5,
   v.c4 + 2 * v.c5,
   2 * v.c2 + v.c3⟩

/-- Linearized Frobenius step $v \mapsto v^3$ in `Vec4` (exact $\mathbb{F}_3$-linear map). -/
def Vec4.frob (v : Vec4) : Vec4 :=
  ⟨v.c0 + v.c2,
   2 * v.c2 + 2 * v.c3,
   v.c2 + 2 * v.c3,
   v.c1 + 2 * v.c2 + v.c3⟩

private lemma mul_three_eq_zero_adjoin (m : ℕ) (z : AdjoinRoot (trinom3 m)) :
    (3 : AdjoinRoot (trinom3 m)) * z = 0 := by
  have h3 : (3 : AdjoinRoot (trinom3 m)) = 0 := by
    rw [← map_ofNat (AdjoinRoot.of (trinom3 m)) 3, show (3 : ZMod 3) = 0 from rfl, map_zero]
  rw [h3, zero_mul]

private lemma add_cube_adjoin (m : ℕ) (x y : AdjoinRoot (trinom3 m)) :
    (x + y) ^ 3 = x ^ 3 + y ^ 3 := by
  have h : (x + y) ^ 3 = x ^ 3 + y ^ 3 + 3 * (x ^ 2 * y + x * y ^ 2) := by ring
  rw [h, mul_three_eq_zero_adjoin, add_zero]

private lemma smul_cube_adjoin (_m : ℕ) (c : ZMod 3) (x : AdjoinRoot (trinom3 _m)) :
    (c • x) ^ 3 = c • x ^ 3 := by
  have hc : c ^ 3 = c := by revert c; decide
  rw [smul_pow, hc]

lemma coordEquiv_frobStep {m : ℕ} (v : Fin (m + 2) → ZMod 3) :
    coordEquiv m ((coordEquiv m).symm v ^ 3) = frobStepVec v := by
  have h3 : (coordEquiv m).symm v ^ 3 =
      ((coordEquiv m).symm v * (coordEquiv m).symm v) * (coordEquiv m).symm v := by ring
  rw [h3, frobStepVec, coordEquiv_symm_mul, coordEquiv_mul]

private lemma frobStepVec_add {m : ℕ} (u v : Fin (m + 2) → ZMod 3) :
    frobStepVec (u + v) = frobStepVec u + frobStepVec v := by
  simp only [← coordEquiv_frobStep, map_add, add_cube_adjoin]

private lemma frobStepVec_smul {m : ℕ} (c : ZMod 3) (u : Fin (m + 2) → ZMod 3) :
    frobStepVec (c • u) = c • frobStepVec u := by
  simp only [← coordEquiv_frobStep, map_smul, smul_cube_adjoin]

lemma Vec6.frob_toFun (v : Vec6) : v.frob.toFun = frobStepVec v.toFun := by
  let b : Fin 6 → Vec6 :=
    ![⟨1, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0⟩,
      ⟨0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0⟩, ⟨0, 0, 0, 0, 0, 1⟩]
  have hb (k : Fin 6) : (b k).frob.toFun = frobStepVec (b k).toFun := by
    have heq : (b k).frob = (((b k).mul (b k)).mul (b k)) := by fin_cases k <;> decide
    rw [heq, Vec6.mul_toFun, Vec6.mul_toFun, mulVec6_eq_polyMulVec, mulVec6_eq_polyMulVec]
    rfl
  have hv : v.toFun = v.c0 • (b 0).toFun + v.c1 • (b 1).toFun + v.c2 • (b 2).toFun +
      v.c3 • (b 3).toFun + v.c4 • (b 4).toFun + v.c5 • (b 5).toFun := by
    ext i; fin_cases i <;> simp [b, Vec6.toFun]
  have hfrob : v.frob.toFun = v.c0 • (b 0).frob.toFun + v.c1 • (b 1).frob.toFun +
      v.c2 • (b 2).frob.toFun + v.c3 • (b 3).frob.toFun + v.c4 • (b 4).frob.toFun +
      v.c5 • (b 5).frob.toFun := by
    ext i; fin_cases i <;> simp [b, Vec6.frob, Vec6.toFun] <;> ring
  rw [hfrob, hv]
  simp only [frobStepVec_add, frobStepVec_smul, hb]

lemma Vec4.frob_toFun (v : Vec4) : v.frob.toFun = frobStepVec v.toFun := by
  let b : Fin 4 → Vec4 :=
    ![⟨1, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩]
  have hb (k : Fin 4) : (b k).frob.toFun = frobStepVec (b k).toFun := by
    have heq : (b k).frob = (((b k).mul (b k)).mul (b k)) := by fin_cases k <;> decide
    rw [heq, Vec4.mul_toFun, Vec4.mul_toFun, mulVec4_eq_polyMulVec, mulVec4_eq_polyMulVec]
    rfl
  have hv : v.toFun = v.c0 • (b 0).toFun + v.c1 • (b 1).toFun + v.c2 • (b 2).toFun +
      v.c3 • (b 3).toFun := by
    ext i; fin_cases i <;> simp [b, Vec4.toFun]
  have hfrob : v.frob.toFun = v.c0 • (b 0).frob.toFun + v.c1 • (b 1).frob.toFun +
      v.c2 • (b 2).frob.toFun + v.c3 • (b 3).frob.toFun := by
    ext i; fin_cases i <;> simp [b, Vec4.frob, Vec4.toFun] <;> ring
  rw [hfrob, hv]
  simp only [frobStepVec_add, frobStepVec_smul, hb]

lemma frob_pow_iter {m : ℕ} (v : Fin (m + 2) → ZMod 3) (k : ℕ) :
    coordEquiv m ((coordEquiv m).symm v ^ 3 ^ k) = frobStepVec^[k] v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul, Function.iterate_succ_apply']
    have hstep := coordEquiv_frobStep (frobStepVec^[k] v)
    have hsymm : (coordEquiv m).symm (frobStepVec^[k] v) = (coordEquiv m).symm v ^ 3 ^ k := by
      rw [← ih, LinearEquiv.symm_apply_apply]
    rwa [hsymm] at hstep

/-- Trace bilinear form $(x, y) \mapsto \mathrm{Tr}_{m+2}(x y)$ on `GaloisField 3 (m + 2)`. -/
noncomputable def traceLinearForm (m : ℕ) :
    LinearMap.BilinForm (ZMod 3) (GaloisField 3 (m + 2)) :=
  Algebra.traceForm (ZMod 3) (GaloisField 3 (m + 2))

lemma traceLinearForm_apply (m : ℕ) (x y : GaloisField 3 (m + 2)) :
    traceLinearForm m x y = Algebra.trace (ZMod 3) (GaloisField 3 (m + 2)) (x * y) := rfl

lemma traceLinearForm_symm (m : ℕ) : (traceLinearForm m).IsSymm :=
  ⟨fun x y ↦ by simp only [traceLinearForm_apply, mul_comm]⟩

lemma traceLinearForm_nondegenerate (m : ℕ) : (traceLinearForm m).Nondegenerate :=
  traceForm_nondegenerate (ZMod 3) (GaloisField 3 (m + 2))

end CoordinateModels

/-! ### Computable Trace Vectors, Matrices, and Primitive Elements -/

section TraceMatricesAndPrimitives

private lemma eval_trace_basis_gen (m : ℕ)
    (e : AdjoinRoot (trinom3 m) ≃ₐ[ZMod 3] GaloisField 3 (m + 2))
    (z : AdjoinRoot (trinom3 m)) :
    Algebra.trace (ZMod 3) (AdjoinRoot (trinom3 m)) z =
      coordEquiv m (∑ k ∈ Finset.range (m + 2), z ^ (3 ^ k)) 0 := by
  have hz : Algebra.trace (ZMod 3) (AdjoinRoot (trinom3 m)) z =
      Algebra.trace (ZMod 3) (GaloisField 3 (m + 2)) (e z) :=
    (Algebra.trace_eq_of_algEquiv e z).symm
  have hfg : algebraMap (ZMod 3) (GaloisField 3 (m + 2))
      (Algebra.trace (ZMod 3) (GaloisField 3 (m + 2)) (e z)) =
      ∑ k ∈ Finset.range (m + 2), (e z) ^ (3 ^ k) := by
    have h := FiniteField.algebraMap_trace_eq_sum_pow
      (K := ZMod 3) (L := GaloisField 3 (m + 2)) (e z)
    rw [Module.finrank_eq_of_rank_eq (by
        have hr : Module.finrank (ZMod 3) (GaloisField 3 (m + 2)) = m + 2 := by
          rw [← e.toLinearEquiv.finrank_eq, (coordEquiv m).finrank_eq, Module.finrank_pi,
            Fintype.card_fin]
        rw [← Module.finrank_eq_rank, hr]), Nat.card_zmod] at h
    exact h
  have hmap : e (∑ k ∈ Finset.range (m + 2), z ^ (3 ^ k)) =
      ∑ k ∈ Finset.range (m + 2), (e z) ^ (3 ^ k) := by
    simp only [map_sum, map_pow]
  have he0 : ∀ c : ZMod 3,
      coordEquiv m (algebraMap (ZMod 3) (AdjoinRoot (trinom3 m)) c) 0 = c := by
    intro c
    have h : algebraMap (ZMod 3) (AdjoinRoot (trinom3 m)) c =
        c • (1 : AdjoinRoot (trinom3 m)) := by
      rw [Algebra.smul_def, mul_one]
    rw [h, map_smul, Pi.smul_apply, coordEquiv_one]; simp
  have heq_alg : algebraMap (ZMod 3) (GaloisField 3 (m + 2))
      (Algebra.trace (ZMod 3) (AdjoinRoot (trinom3 m)) z) =
      e (∑ k ∈ Finset.range (m + 2), z ^ (3 ^ k)) := by
    rw [hz, hfg, ← hmap]
  have heq_adj : algebraMap (ZMod 3) (AdjoinRoot (trinom3 m))
      (Algebra.trace (ZMod 3) (AdjoinRoot (trinom3 m)) z) =
      ∑ k ∈ Finset.range (m + 2), z ^ (3 ^ k) := by
    apply e.injective
    rwa [AlgEquiv.commutes]
  have h0' := congrArg (fun u ↦ coordEquiv m u 0) heq_adj
  rwa [he0] at h0'

private def traceFrobVec6 (v : Vec6) : ZMod 3 :=
  let v1 := v.frob
  let v2 := v1.frob
  let v3 := v2.frob
  let v4 := v3.frob
  let v5 := v4.frob
  v.c0 + v1.c0 + v2.c0 + v3.c0 + v4.c0 + v5.c0

private def traceFrobVec4 (v : Vec4) : ZMod 3 :=
  let v1 := v.frob
  let v2 := v1.frob
  let v3 := v2.frob
  v.c0 + v1.c0 + v2.c0 + v3.c0

private lemma trace_adjoin6_eq (v : Vec6) :
    Algebra.trace (ZMod 3) (AdjoinRoot (trinom3 4)) ((coordEquiv 4).symm v.toFun) =
      traceFrobVec6 v := by
  rw [eval_trace_basis_gen 4 equivGF36, map_sum, Finset.sum_apply,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [frob_pow_iter, Function.iterate_zero, Function.iterate_succ, Function.comp_apply,
    id_eq, ← Vec6.frob_toFun]
  rfl

private lemma trace_adjoin4_eq (v : Vec4) :
    Algebra.trace (ZMod 3) (AdjoinRoot (trinom3 2)) ((coordEquiv 2).symm v.toFun) =
      traceFrobVec4 v := by
  rw [eval_trace_basis_gen 2 equivGF34, map_sum, Finset.sum_apply,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [frob_pow_iter, Function.iterate_zero, Function.iterate_succ, Function.comp_apply,
    id_eq, ← Vec4.frob_toFun]
  rfl

/-- Explicit trace vector on the power basis of $\mathbb{F}_{3^6} = \mathbb{F}_3[X]/(X^6 + X^5 +
2)$. -/
def traceVec6 : Fin 6 → ZMod 3 := ![0, 2, 1, 2, 1, 2]

/-- Explicit trace vector on the power basis of $\mathbb{F}_{3^4} = \mathbb{F}_3[X]/(X^4 + X^3 +
2)$. -/
def traceVec4 : Fin 4 → ZMod 3 := ![1, 2, 1, 2]

lemma traceVec6_def : traceVec6 = ![0, 2, 1, 2, 1, 2] := rfl

lemma traceVec4_def : traceVec4 = ![1, 2, 1, 2] := rfl

lemma traceVec6_coords :
    traceVec6 0 = 0 ∧ traceVec6 1 = 2 ∧ traceVec6 2 = 1 ∧
      traceVec6 3 = 2 ∧ traceVec6 4 = 1 ∧ traceVec6 5 = 2 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

lemma traceVec4_coords :
    traceVec4 0 = 1 ∧ traceVec4 1 = 2 ∧ traceVec4 2 = 1 ∧ traceVec4 3 = 2 :=
  ⟨rfl, rfl, rfl, rfl⟩

private lemma eval_trace_basis_6 :
    ∀ i : Fin 6,
      Algebra.trace (ZMod 3) (AdjoinRoot (trinom3 4)) (AdjoinRoot.root (trinom3 4) ^ i.val) =
        traceVec6 i := by
  let b : Fin 6 → Vec6 :=
    ![⟨1, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0⟩,
      ⟨0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0⟩, ⟨0, 0, 0, 0, 0, 1⟩]
  have hbasis (i : Fin 6) :
      AdjoinRoot.root (trinom3 4) ^ i.val = (coordEquiv 4).symm (b i).toFun := by
    have hp : (b i).toFun = Pi.single i 1 := by
      fin_cases i <;> ext j <;> fin_cases j <;> decide
    rw [hp, coordEquiv_symm, Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [hj]
    · intro h; exact absurd (Finset.mem_univ i) h
  intro i
  rw [hbasis i, trace_adjoin6_eq]
  fin_cases i <;> decide

private lemma eval_trace_basis_4 :
    ∀ i : Fin 4,
      Algebra.trace (ZMod 3) (AdjoinRoot (trinom3 2)) (AdjoinRoot.root (trinom3 2) ^ i.val) =
        traceVec4 i := by
  let b : Fin 4 → Vec4 :=
    ![⟨1, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩]
  have hbasis (i : Fin 4) :
      AdjoinRoot.root (trinom3 2) ^ i.val = (coordEquiv 2).symm (b i).toFun := by
    have hp : (b i).toFun = Pi.single i 1 := by
      fin_cases i <;> ext j <;> fin_cases j <;> decide
    rw [hp, coordEquiv_symm, Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [hj]
    · intro h; exact absurd (Finset.mem_univ i) h
  intro i
  rw [hbasis i, trace_adjoin4_eq]
  fin_cases i <;> decide

lemma trace_adjoin6_dot (u : Fin 6 → ZMod 3) :
    Algebra.trace (ZMod 3) (AdjoinRoot (trinom3 4)) ((coordEquiv 4).symm u) =
      u ⬝ᵥ traceVec6 := by
  rw [coordEquiv_symm, map_sum]
  simp only [LinearMap.map_smul_of_tower, smul_eq_mul, eval_trace_basis_6, dotProduct, traceVec6]

lemma trace_adjoin4_dot (u : Fin 4 → ZMod 3) :
    Algebra.trace (ZMod 3) (AdjoinRoot (trinom3 2)) ((coordEquiv 2).symm u) =
      u ⬝ᵥ traceVec4 := by
  rw [coordEquiv_symm, map_sum]
  simp only [LinearMap.map_smul_of_tower, smul_eq_mul, eval_trace_basis_4, dotProduct, traceVec4]

/-- Trace Gram matrix of the power basis in $\mathbb{F}_{3^6} = \mathbb{F}_3[X]/(X^6 + X^5 + 2)$. -/
def traceMat6 : Matrix (Fin 6) (Fin 6) (ZMod 3) :=
  Matrix.of fun i j ↦
    if i = 0 then ![0, 2, 1, 2, 1, 2] j
    else if i = 1 then ![2, 1, 2, 1, 2, 1] j
    else if i = 2 then ![1, 2, 1, 2, 1, 1] j
    else if i = 3 then ![2, 1, 2, 1, 1, 0] j
    else if i = 4 then ![1, 2, 1, 1, 0, 2] j
    else ![2, 1, 1, 0, 2, 2] j

/-- Trace Gram matrix of the power basis in $\mathbb{F}_{3^4} = \mathbb{F}_3[X]/(X^4 + X^3 + 2)$. -/
def traceMat4 : Matrix (Fin 4) (Fin 4) (ZMod 3) :=
  Matrix.of fun i j ↦
    if i = 0 then ![1, 2, 1, 2] j
    else if i = 1 then ![2, 1, 2, 2] j
    else if i = 2 then ![1, 2, 2, 0] j
    else ![2, 2, 0, 1] j

private lemma traceMat6_eq_basis (i j : Fin 6) :
    traceMat6 i j = (polyMulVec (Pi.single i 1) (Pi.single j 1)) ⬝ᵥ traceVec6 := by
  let b : Fin 6 → Vec6 :=
    ![⟨1, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0⟩,
      ⟨0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0⟩, ⟨0, 0, 0, 0, 0, 1⟩]
  have hbi : Pi.single i (1 : ZMod 3) = (b i).toFun := by
    fin_cases i <;> ext k <;> fin_cases k <;> decide
  have hbj : Pi.single j (1 : ZMod 3) = (b j).toFun := by
    fin_cases j <;> ext k <;> fin_cases k <;> decide
  rw [hbi, hbj, ← mulVec6_eq_polyMulVec, ← Vec6.mul_toFun]
  fin_cases i <;> fin_cases j <;> decide

private lemma traceMat4_eq_basis (i j : Fin 4) :
    traceMat4 i j = (polyMulVec (Pi.single i 1) (Pi.single j 1)) ⬝ᵥ traceVec4 := by
  let b : Fin 4 → Vec4 :=
    ![⟨1, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩]
  have hbi : Pi.single i (1 : ZMod 3) = (b i).toFun := by
    fin_cases i <;> ext k <;> fin_cases k <;> decide
  have hbj : Pi.single j (1 : ZMod 3) = (b j).toFun := by
    fin_cases j <;> ext k <;> fin_cases k <;> decide
  rw [hbi, hbj, ← mulVec4_eq_polyMulVec, ← Vec4.mul_toFun]
  fin_cases i <;> fin_cases j <;> decide

/-- Explicit inverse of `traceMat6`. -/
def traceMat6Inv : Matrix (Fin 6) (Fin 6) (ZMod 3) :=
  Matrix.of fun i j ↦
    if i = 0 then ![2, 2, 0, 0, 0, 0] j
    else if i = 1 then ![2, 0, 0, 0, 2, 2] j
    else if i = 2 then ![0, 0, 0, 2, 1, 2] j
    else if i = 3 then ![0, 0, 2, 1, 2, 0] j
    else if i = 4 then ![0, 2, 1, 2, 0, 0] j
    else ![0, 2, 2, 0, 0, 0] j

/-- Explicit inverse of `traceMat4`. -/
def traceMat4Inv : Matrix (Fin 4) (Fin 4) (ZMod 3) :=
  Matrix.of fun i j ↦
    if i = 0 then ![1, 0, 1, 1] j
    else if i = 1 then ![0, 1, 2, 1] j
    else if i = 2 then ![1, 2, 1, 0] j
    else ![1, 1, 0, 0] j

lemma traceMat4_mul_inv : traceMat4 * traceMat4Inv = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> decide
lemma traceMat4_inv_mul : traceMat4Inv * traceMat4 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> decide
lemma traceMat6_mul_inv : traceMat6 * traceMat6Inv = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> decide
lemma traceMat6_inv_mul : traceMat6Inv * traceMat6 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> decide
lemma traceMat6_transpose : traceMat6.transpose = traceMat6 := by
  ext i j; fin_cases i <;> fin_cases j <;> decide
lemma traceMat4_transpose : traceMat4.transpose = traceMat4 := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

private lemma traceLinearForm6_eq (u v : Fin 6 → ZMod 3) :
    traceLinearForm 4 (equivGF36 ((coordEquiv 4).symm u)) (equivGF36 ((coordEquiv 4).symm v)) =
      (traceMat6.mulVec u) ⬝ᵥ v := by
  have heq :
      traceLinearForm 4 (equivGF36 ((coordEquiv 4).symm u)) (equivGF36 ((coordEquiv 4).symm v)) =
        Algebra.trace (ZMod 3) (AdjoinRoot (trinom3 4))
          ((coordEquiv 4).symm (polyMulVec u v)) := by
    rw [traceLinearForm_apply, ← map_mul, ← Algebra.trace_eq_of_algEquiv equivGF36,
      coordEquiv_symm_mul 4]
  rw [heq, trace_adjoin6_dot]
  have hu : u = ∑ i : Fin 6, u i • Pi.single i 1 := by
    simpa using ((Pi.basisFun (ZMod 3) (Fin 6)).sum_repr u).symm
  have hv : v = ∑ j : Fin 6, v j • Pi.single j 1 := by
    simpa using ((Pi.basisFun (ZMod 3) (Fin 6)).sum_repr v).symm
  have hmul_eq : polyMulVec u v =
      coordEquiv 4 ((coordEquiv 4).symm u * (coordEquiv 4).symm v) :=
    (coordEquiv_mul 4 u v).symm
  rw [hmul_eq]
  conv_lhs =>
    arg 1; arg 2; rw [hu, hv, map_sum, map_sum]
    simp only [map_smul, Finset.sum_mul, Finset.mul_sum, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm]
  simp only [map_sum, map_smul, coordEquiv_mul]
  rw [sum_dotProduct]
  simp only [sum_dotProduct, smul_dotProduct, smul_eq_mul, ← traceMat6_eq_basis]
  simp only [dotProduct, Matrix.mulVec]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsym : traceMat6 j i = traceMat6 i j := by
    simpa using congrFun (congrFun traceMat6_transpose i) j
  rw [hsym]
  ring

private lemma traceLinearForm4_eq (u v : Fin 4 → ZMod 3) :
    traceLinearForm 2 (equivGF34 ((coordEquiv 2).symm u)) (equivGF34 ((coordEquiv 2).symm v)) =
      (traceMat4.mulVec u) ⬝ᵥ v := by
  have heq :
      traceLinearForm 2 (equivGF34 ((coordEquiv 2).symm u)) (equivGF34 ((coordEquiv 2).symm v)) =
        Algebra.trace (ZMod 3) (AdjoinRoot (trinom3 2))
          ((coordEquiv 2).symm (polyMulVec u v)) := by
    rw [traceLinearForm_apply, ← map_mul, ← Algebra.trace_eq_of_algEquiv equivGF34,
      coordEquiv_symm_mul 2]
  rw [heq, trace_adjoin4_dot]
  have hu : u = ∑ i : Fin 4, u i • Pi.single i 1 := by
    simpa using ((Pi.basisFun (ZMod 3) (Fin 4)).sum_repr u).symm
  have hv : v = ∑ j : Fin 4, v j • Pi.single j 1 := by
    simpa using ((Pi.basisFun (ZMod 3) (Fin 4)).sum_repr v).symm
  have hmul_eq : polyMulVec u v =
      coordEquiv 2 ((coordEquiv 2).symm u * (coordEquiv 2).symm v) :=
    (coordEquiv_mul 2 u v).symm
  rw [hmul_eq]
  conv_lhs =>
    arg 1; arg 2; rw [hu, hv, map_sum, map_sum]
    simp only [map_smul, Finset.sum_mul, Finset.mul_sum, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm]
  simp only [map_sum, map_smul, coordEquiv_mul]
  rw [sum_dotProduct]
  simp only [sum_dotProduct, smul_dotProduct, smul_eq_mul, ← traceMat4_eq_basis]
  simp only [dotProduct, Matrix.mulVec]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsym : traceMat4 j i = traceMat4 i j := by
    simpa using congrFun (congrFun traceMat4_transpose i) j
  rw [hsym]
  ring

/-- $\mathbb{F}_3$-linear isomorphism between `GaloisField 3 6` and `Fin 6 → ZMod 3`. -/
noncomputable def traceEquiv6 : GaloisField 3 6 ≃ₗ[ZMod 3] (Fin 6 → ZMod 3) :=
  equivGF36.symm.toLinearEquiv.trans (coordEquiv 4)

/-- $\mathbb{F}_3$-linear isomorphism between `GaloisField 3 4` and `Fin 4 → ZMod 3`. -/
noncomputable def traceEquiv4 : GaloisField 3 4 ≃ₗ[ZMod 3] (Fin 4 → ZMod 3) :=
  equivGF34.symm.toLinearEquiv.trans (coordEquiv 2)

lemma traceEquiv6_symm_apply (u : Fin 6 → ZMod 3) :
    traceEquiv6.symm u = equivGF36 ((coordEquiv 4).symm u) := rfl

lemma traceEquiv4_symm_apply (u : Fin 4 → ZMod 3) :
    traceEquiv4.symm u = equivGF34 ((coordEquiv 2).symm u) := rfl

/-- Linear automorphism of `Fin 6 → ZMod 3` given by multiplication by `traceMat6`. -/
def traceMulEquiv6 : (Fin 6 → ZMod 3) ≃ₗ[ZMod 3] (Fin 6 → ZMod 3) :=
  { toFun := traceMat6.mulVec, invFun := traceMat6Inv.mulVec,
    map_add' := fun u v ↦ Matrix.mulVec_add _ u v,
    map_smul' := fun c u ↦ Matrix.mulVec_smul _ c u,
    left_inv := fun u ↦ by
      rw [Matrix.mulVec_mulVec, traceMat6_inv_mul, Matrix.one_mulVec],
    right_inv := fun u ↦ by
      rw [Matrix.mulVec_mulVec, traceMat6_mul_inv, Matrix.one_mulVec] }

/-- Linear automorphism of `Fin 4 → ZMod 3` given by multiplication by `traceMat4`. -/
def traceMulEquiv4 : (Fin 4 → ZMod 3) ≃ₗ[ZMod 3] (Fin 4 → ZMod 3) :=
  { toFun := traceMat4.mulVec, invFun := traceMat4Inv.mulVec,
    map_add' := fun u v ↦ Matrix.mulVec_add _ u v,
    map_smul' := fun c u ↦ Matrix.mulVec_smul _ c u,
    left_inv := fun u ↦ by
      rw [Matrix.mulVec_mulVec, traceMat4_inv_mul, Matrix.one_mulVec],
    right_inv := fun u ↦ by
      rw [Matrix.mulVec_mulVec, traceMat4_mul_inv, Matrix.one_mulVec] }

lemma traceMulEquiv6_apply (u : Fin 6 → ZMod 3) : traceMulEquiv6 u = traceMat6.mulVec u := rfl

lemma traceMulEquiv4_apply (u : Fin 4 → ZMod 3) : traceMulEquiv4 u = traceMat4.mulVec u := rfl

/-- Explicit coordinate evaluation of `traceMulEquiv6`. -/
lemma traceMulEquiv6_eval_coords (u : Fin 6 → ZMod 3) :
    traceMulEquiv6 u 0 = 2 * u 1 + u 2 + 2 * u 3 + u 4 + 2 * u 5 ∧
      traceMulEquiv6 u 1 = 2 * u 0 + u 1 + 2 * u 2 + u 3 + 2 * u 4 + u 5 ∧
      traceMulEquiv6 u 2 = u 0 + 2 * u 1 + u 2 + 2 * u 3 + u 4 + u 5 ∧
      traceMulEquiv6 u 3 = 2 * u 0 + u 1 + 2 * u 2 + u 3 + u 4 ∧
      traceMulEquiv6 u 4 = u 0 + 2 * u 1 + u 2 + u 3 + 2 * u 5 ∧
      traceMulEquiv6 u 5 = 2 * u 0 + u 1 + u 2 + 2 * u 4 + 2 * u 5 := by
  have hm (i : Fin 6) : traceMulEquiv6 u i = ∑ j : Fin 6, traceMat6 i j * u j := rfl
  have hrow (i j : Fin 6) : traceMat6 i j =
      ![![0, 2, 1, 2, 1, 2], ![2, 1, 2, 1, 2, 1], ![1, 2, 1, 2, 1, 1],
        ![2, 1, 2, 1, 1, 0], ![1, 2, 1, 1, 0, 2], ![2, 1, 1, 0, 2, 2]] i j := by
    fin_cases i <;> fin_cases j <;> decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [hm, Fin.sum_univ_six]; simp only [hrow]; norm_num)

/-- Explicit coordinate evaluation of `traceMulEquiv4`. -/
lemma traceMulEquiv4_eval_coords (u : Fin 4 → ZMod 3) :
    traceMulEquiv4 u 0 = u 0 + 2 * u 1 + u 2 + 2 * u 3 ∧
      traceMulEquiv4 u 1 = 2 * u 0 + u 1 + 2 * u 2 + 2 * u 3 ∧
      traceMulEquiv4 u 2 = u 0 + 2 * u 1 + 2 * u 2 ∧
      traceMulEquiv4 u 3 = 2 * u 0 + 2 * u 1 + u 3 := by
  have hm (i : Fin 4) : traceMulEquiv4 u i = ∑ j : Fin 4, traceMat4 i j * u j := rfl
  have hrow (i j : Fin 4) : traceMat4 i j =
      ![![1, 2, 1, 2], ![2, 1, 2, 2], ![1, 2, 2, 0], ![2, 2, 0, 1]] i j := by
    fin_cases i <;> fin_cases j <;> decide
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (rw [hm, Fin.sum_univ_four]; simp only [hrow]; norm_num)

lemma traceLinearForm6_transport (α x : GaloisField 3 6) :
    traceLinearForm 4 α x =
      dotProductBilin (ZMod 3) (ZMod 3) (traceMulEquiv6 (traceEquiv6 α)) (traceEquiv6 x) := by
  have hα : α = equivGF36 ((coordEquiv 4).symm (traceEquiv6 α)) :=
    (traceEquiv6.symm_apply_apply α).symm
  have hx : x = equivGF36 ((coordEquiv 4).symm (traceEquiv6 x)) :=
    (traceEquiv6.symm_apply_apply x).symm
  conv_lhs => rw [hα, hx, traceLinearForm6_eq]
  rfl

lemma traceLinearForm4_transport (α x : GaloisField 3 4) :
    traceLinearForm 2 α x =
      dotProductBilin (ZMod 3) (ZMod 3) (traceMulEquiv4 (traceEquiv4 α)) (traceEquiv4 x) := by
  have hα : α = equivGF34 ((coordEquiv 2).symm (traceEquiv4 α)) :=
    (traceEquiv4.symm_apply_apply α).symm
  have hx : x = equivGF34 ((coordEquiv 2).symm (traceEquiv4 x)) :=
    (traceEquiv4.symm_apply_apply x).symm
  conv_lhs => rw [hα, hx, traceLinearForm4_eq]
  rfl

lemma walsh_trace6_eq_fast (gVec : (Fin 6 → ZMod 3) → ZMod 3) (g : GaloisField 3 6 → ZMod 3)
    (hg : ∀ u, g (equivGF36 ((coordEquiv 4).symm u)) = gVec u) (α : GaloisField 3 6) :
    paryWalshTransform (traceLinearForm 4) g α =
      fastPAryWalsh gVec (traceMulEquiv6 (traceEquiv6 α)) := by
  rw [← paryWalshTransform_eq_fastPAryWalsh, paryWalshTransform_def, paryWalshTransform_def]
  refine Finset.sum_bij (fun x _ ↦ traceEquiv6 x) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ traceEquiv6.injective h)
    (fun u _ ↦ ⟨traceEquiv6.symm u, Finset.mem_univ _, traceEquiv6.apply_symm_apply u⟩)
    fun x _ ↦ ?_
  have hx : x = equivGF36 ((coordEquiv 4).symm (traceEquiv6 x)) :=
    (traceEquiv6.symm_apply_apply x).symm
  have h1 : g x = gVec (traceEquiv6 x) := by conv_lhs => rw [hx, hg]
  have h2 : traceLinearForm 4 α x =
      dotProductBilin (ZMod 3) (ZMod 3) (traceMulEquiv6 (traceEquiv6 α)) (traceEquiv6 x) :=
    traceLinearForm6_transport α x
  rw [h1, h2]

lemma walsh_trace6_eq_fast_dual (gVec : (Fin 6 → ZMod 3) → ZMod 3) (g : GaloisField 3 6 → ZMod 3)
    (hg : ∀ v, g (equivGF36 ((coordEquiv 4).symm (traceMulEquiv6.symm v))) = gVec v)
    (α : GaloisField 3 6) :
    paryWalshTransform (traceLinearForm 4) g α = fastPAryWalsh gVec (traceEquiv6 α) := by
  rw [← paryWalshTransform_eq_fastPAryWalsh, paryWalshTransform_def, paryWalshTransform_def]
  refine Finset.sum_bij (fun x _ ↦ traceMulEquiv6 (traceEquiv6 x)) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ traceEquiv6.injective (traceMulEquiv6.injective h))
    (fun v _ ↦ ⟨traceEquiv6.symm (traceMulEquiv6.symm v), Finset.mem_univ _,
      by simp [traceEquiv6.apply_symm_apply, traceMulEquiv6.apply_symm_apply]⟩)
    fun x _ ↦ ?_
  have hx :
      x = equivGF36 ((coordEquiv 4).symm (traceMulEquiv6.symm (traceMulEquiv6 (traceEquiv6 x)))) :=
    by rw [traceMulEquiv6.symm_apply_apply]; exact (traceEquiv6.symm_apply_apply x).symm
  have h1 : g x = gVec (traceMulEquiv6 (traceEquiv6 x)) := by conv_lhs => rw [hx, hg]
  have hsym :
      dotProductBilin (ZMod 3) (ZMod 3) (traceMulEquiv6 (traceEquiv6 α)) (traceEquiv6 x) =
        dotProductBilin (ZMod 3) (ZMod 3) (traceEquiv6 α) (traceMulEquiv6 (traceEquiv6 x)) := by
    change traceMat6.mulVec (traceEquiv6 α) ⬝ᵥ traceEquiv6 x =
      traceEquiv6 α ⬝ᵥ traceMat6.mulVec (traceEquiv6 x)
    rw [← Matrix.vecMul_transpose, traceMat6_transpose, Matrix.dotProduct_mulVec]
  rw [h1]
  have htr : traceLinearForm 4 α x =
      dotProductBilin (ZMod 3) (ZMod 3) (traceMulEquiv6 (traceEquiv6 α)) (traceEquiv6 x) :=
    traceLinearForm6_transport α x
  rw [htr, hsym]

lemma walsh_trace4_eq_fast (gVec : (Fin 4 → ZMod 3) → ZMod 3) (g : GaloisField 3 4 → ZMod 3)
    (hg : ∀ u, g (equivGF34 ((coordEquiv 2).symm u)) = gVec u) (α : GaloisField 3 4) :
    paryWalshTransform (traceLinearForm 2) g α =
      fastPAryWalsh gVec (traceMulEquiv4 (traceEquiv4 α)) := by
  rw [← paryWalshTransform_eq_fastPAryWalsh, paryWalshTransform_def, paryWalshTransform_def]
  refine Finset.sum_bij (fun x _ ↦ traceEquiv4 x) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ traceEquiv4.injective h)
    (fun u _ ↦ ⟨traceEquiv4.symm u, Finset.mem_univ _, traceEquiv4.apply_symm_apply u⟩)
    fun x _ ↦ ?_
  have hx : x = equivGF34 ((coordEquiv 2).symm (traceEquiv4 x)) :=
    (traceEquiv4.symm_apply_apply x).symm
  have h1 : g x = gVec (traceEquiv4 x) := by conv_lhs => rw [hx, hg]
  have h2 : traceLinearForm 2 α x =
      dotProductBilin (ZMod 3) (ZMod 3) (traceMulEquiv4 (traceEquiv4 α)) (traceEquiv4 x) :=
    traceLinearForm4_transport α x
  rw [h1, h2]

lemma walsh_trace4_eq_fast_dual (gVec : (Fin 4 → ZMod 3) → ZMod 3) (g : GaloisField 3 4 → ZMod 3)
    (hg : ∀ v, g (equivGF34 ((coordEquiv 2).symm (traceMulEquiv4.symm v))) = gVec v)
    (α : GaloisField 3 4) :
    paryWalshTransform (traceLinearForm 2) g α = fastPAryWalsh gVec (traceEquiv4 α) := by
  rw [← paryWalshTransform_eq_fastPAryWalsh, paryWalshTransform_def, paryWalshTransform_def]
  refine Finset.sum_bij (fun x _ ↦ traceMulEquiv4 (traceEquiv4 x)) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ traceEquiv4.injective (traceMulEquiv4.injective h))
    (fun v _ ↦ ⟨traceEquiv4.symm (traceMulEquiv4.symm v), Finset.mem_univ _,
      by simp [traceEquiv4.apply_symm_apply, traceMulEquiv4.apply_symm_apply]⟩)
    fun x _ ↦ ?_
  have hx :
      x = equivGF34 ((coordEquiv 2).symm (traceMulEquiv4.symm (traceMulEquiv4 (traceEquiv4 x)))) :=
    by rw [traceMulEquiv4.symm_apply_apply]; exact (traceEquiv4.symm_apply_apply x).symm
  have h1 : g x = gVec (traceMulEquiv4 (traceEquiv4 x)) := by conv_lhs => rw [hx, hg]
  have hsym :
      dotProductBilin (ZMod 3) (ZMod 3) (traceMulEquiv4 (traceEquiv4 α)) (traceEquiv4 x) =
        dotProductBilin (ZMod 3) (ZMod 3) (traceEquiv4 α) (traceMulEquiv4 (traceEquiv4 x)) := by
    change traceMat4.mulVec (traceEquiv4 α) ⬝ᵥ traceEquiv4 x =
      traceEquiv4 α ⬝ᵥ traceMat4.mulVec (traceEquiv4 x)
    rw [← Matrix.vecMul_transpose, traceMat4_transpose, Matrix.dotProduct_mulVec]
  rw [h1]
  have htr : traceLinearForm 2 α x =
      dotProductBilin (ZMod 3) (ZMod 3) (traceMulEquiv4 (traceEquiv4 α)) (traceEquiv4 x) :=
    traceLinearForm4_transport α x
  rw [htr, hsym]

/-- `polyDecode`-form forward Walsh transport on $\mathbb{F}_{3^6}$. -/
lemma walsh_trace6_eq_polyDecode (gVec : (Fin 6 → ZMod 3) → ZMod 3) (g : GaloisField 3 6 → ZMod 3)
    (hg : ∀ u, g (equivGF36 ((coordEquiv 4).symm u)) = gVec u) (α : GaloisField 3 6) :
    paryWalshTransform (traceLinearForm 4) g α =
      polyDecode 3 ((fastPAryWalshTable 3 6 gVec).getD
        (vecToNat (traceMulEquiv6 (traceEquiv6 α))) []) :=
  walsh_trace6_eq_fast gVec g hg α

/-- `polyDecode`-form dual Walsh transport on $\mathbb{F}_{3^6}$. -/
lemma walsh_trace6_eq_polyDecode_dual (gVec : (Fin 6 → ZMod 3) → ZMod 3)
    (g : GaloisField 3 6 → ZMod 3)
    (hg : ∀ v, g (equivGF36 ((coordEquiv 4).symm (traceMulEquiv6.symm v))) = gVec v)
    (α : GaloisField 3 6) :
    paryWalshTransform (traceLinearForm 4) g α =
      polyDecode 3 ((fastPAryWalshTable 3 6 gVec).getD (vecToNat (traceEquiv6 α)) []) :=
  walsh_trace6_eq_fast_dual gVec g hg α

/-- `polyDecode`-form forward Walsh transport on $\mathbb{F}_{3^4}$. -/
lemma walsh_trace4_eq_polyDecode (gVec : (Fin 4 → ZMod 3) → ZMod 3) (g : GaloisField 3 4 → ZMod 3)
    (hg : ∀ u, g (equivGF34 ((coordEquiv 2).symm u)) = gVec u) (α : GaloisField 3 4) :
    paryWalshTransform (traceLinearForm 2) g α =
      polyDecode 3 ((fastPAryWalshTable 3 4 gVec).getD
        (vecToNat (traceMulEquiv4 (traceEquiv4 α))) []) :=
  walsh_trace4_eq_fast gVec g hg α

/-- `polyDecode`-form dual Walsh transport on $\mathbb{F}_{3^4}$. -/
lemma walsh_trace4_eq_polyDecode_dual (gVec : (Fin 4 → ZMod 3) → ZMod 3)
    (g : GaloisField 3 4 → ZMod 3)
    (hg : ∀ v, g (equivGF34 ((coordEquiv 2).symm (traceMulEquiv4.symm v))) = gVec v)
    (α : GaloisField 3 4) :
    paryWalshTransform (traceLinearForm 2) g α =
      polyDecode 3 ((fastPAryWalshTable 3 4 gVec).getD (vecToNat (traceEquiv4 α)) []) :=
  walsh_trace4_eq_fast_dual gVec g hg α

/-- Primitive element $\lambda \in \mathbb{F}_{3^6}$ corresponding to the root of
$X^6 + X^5 + 2$. -/
noncomputable def sporadicPrim6 : GaloisField 3 6 :=
  equivGF36 (AdjoinRoot.root (trinom3 4))

/-- Primitive element $w \in \mathbb{F}_{3^4}$ corresponding to the root of $X^4 + X^3 + 2$. -/
noncomputable def sporadicPrim4 : GaloisField 3 4 :=
  equivGF34 (AdjoinRoot.root (trinom3 2))

/-- Definitional unfolding of `sporadicPrim6`. -/
lemma sporadicPrim6_def : sporadicPrim6 = equivGF36 (AdjoinRoot.root (trinom3 4)) := rfl

/-- Definitional unfolding of `sporadicPrim4`. -/
lemma sporadicPrim4_def : sporadicPrim4 = equivGF34 (AdjoinRoot.root (trinom3 2)) := rfl

private lemma root_trinom3_ne_zero {m : ℕ} (hirr : Irreducible (trinom3 m)) :
    AdjoinRoot.root (trinom3 m) ≠ 0 := by
  intro h0
  have h0' := AdjoinRoot.eval₂_root (trinom3 m)
  rw [h0] at h0'
  have hc : (trinom3 m).coeff 0 = 2 := by
    simp [trinom3, Polynomial.coeff_X_pow, Polynomial.coeff_C]
  have hev : Polynomial.eval₂ (AdjoinRoot.of (trinom3 m)) 0 (trinom3 m) =
      AdjoinRoot.of (trinom3 m) 2 := by
    rw [Polynomial.eval₂_at_zero, hc]
  rw [hev] at h0'
  have h2 : (2 : AdjoinRoot (trinom3 m)) = 0 := h0'
  have h1 : (1 : AdjoinRoot (trinom3 m)) = 0 := by
    have h3 : (3 : AdjoinRoot (trinom3 m)) = 0 := by
      rw [← map_ofNat (AdjoinRoot.of (trinom3 m)) 3, show (3 : ZMod 3) = 0 from rfl, map_zero]
    linear_combination h3 - h2
  have hnt : Nontrivial (AdjoinRoot (trinom3 m)) := by
    have : Fact (Irreducible (trinom3 m)) := ⟨hirr⟩
    infer_instance
  exact one_ne_zero h1

/-- Order of `sporadicPrim6` in $\mathbb{F}_{3^6}^\times$ is $3^6 - 1 = 728$ (primitivity). -/
theorem orderOf_sporadicPrim6 : orderOf sporadicPrim6 = 728 := by
  have hne0 : sporadicPrim6 ≠ 0 := by
    intro h0
    have hr := equivGF36.injective (h0.trans (map_zero equivGF36).symm)
    exact root_trinom3_ne_zero irreducible_trinom6 hr
  have hunit : IsUnit sporadicPrim6 := hne0.isUnit
  have h728 : sporadicPrim6 ^ 728 = 1 := by
    have hcard : Fintype.card (GaloisField 3 6)ˣ = 728 := by
      rw [Fintype.card_units, ← Nat.card_eq_fintype_card, GaloisField.card 3 6 (by decide)]
      norm_num
    have hpow := pow_card_eq_one (x := hunit.unit)
    rw [hcard] at hpow
    simpa [Units.ext_iff] using hunit.unit_spec ▸ congrArg Units.val hpow
  have hsub : ∀ p ∈ ({2, 7, 13} : Finset ℕ), sporadicPrim6 ^ (728 / p) ≠ 1 := by
    have hrt : (AdjoinRoot.root (trinom3 4) : AdjoinRoot (trinom3 4)) =
        (coordEquiv 4).symm (⟨0, 1, 0, 0, 0, 0⟩ : Vec6).toFun := by
      have hvec : (Pi.single (1 : Fin 6) (1 : ZMod 3)) =
          (⟨0, 1, 0, 0, 0, 0⟩ : Vec6).toFun := by
        ext i; fin_cases i <;> decide
      rw [← hvec, ← coordEquiv_root 4, LinearEquiv.symm_apply_apply]
    have hp (bs : List Bool) (hk : (Vec6.powBits ⟨0, 1, 0, 0, 0, 0⟩ bs).c0 ≠ 1) :
        sporadicPrim6 ^ bitsVal bs ≠ 1 := by
      intro h1
      rw [sporadicPrim6, ← map_pow, hrt, ← map_one equivGF36] at h1
      have h2 := congrArg (coordEquiv 4) (equivGF36.injective h1)
      rw [coordEquiv6_powBits, coordEquiv_one 4] at h2
      exact hk (by simpa [Vec6.toFun] using congrFun h2 0)
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl
    · exact (show bitsVal [false, false, true, true, false, true, true, false, true] = 728 / 2
        by decide) ▸ hp _ (by decide)
    · exact (show bitsVal [false, false, false, true, false, true, true] = 728 / 7
        by decide) ▸ hp _ (by decide)
    · exact (show bitsVal [false, false, false, true, true, true] = 728 / 13
        by decide) ▸ hp _ (by decide)
  have hord_dvd : orderOf sporadicPrim6 ∣ 728 := orderOf_dvd_of_pow_eq_one h728
  by_contra hne
  have hlt : orderOf sporadicPrim6 < 728 := lt_of_le_of_ne (Nat.le_of_dvd (by decide) hord_dvd) hne
  obtain ⟨k, hk⟩ := hord_dvd
  have hk_ne1 : k ≠ 1 := by
    rintro rfl
    rw [mul_one] at hk
    exact hlt.ne hk.symm
  obtain ⟨q, hqp, hqk⟩ := Nat.exists_prime_and_dvd hk_ne1
  have hq728 : q ∣ 728 := dvd_trans hqk ⟨orderOf sporadicPrim6, by linarith⟩
  have hq_mem : q ∈ ({2, 7, 13} : Finset ℕ) := by
    have hfac : 728 = 2 ^ 3 * 7 * 13 := by decide
    rw [hfac] at hq728
    rcases hqp.dvd_mul.mp hq728 with h27 | h13
    · rcases hqp.dvd_mul.mp h27 with h23 | h7
      · have := (Nat.dvd_prime Nat.prime_two).mp (hqp.dvd_of_dvd_pow h23)
        rcases this with rfl | rfl
        · exact absurd rfl hqp.ne_one
        · simp
      · rw [Nat.dvd_prime (by decide : Nat.Prime 7)] at h7
        rcases h7 with rfl | rfl <;> [exact absurd rfl hqp.ne_one; simp]
    · rw [Nat.dvd_prime (by decide : Nat.Prime 13)] at h13
      rcases h13 with rfl | rfl <;> [exact absurd rfl hqp.ne_one; simp]
  obtain ⟨t, ht⟩ := hqk
  have hmul : 728 = q * (orderOf sporadicPrim6 * t) := by rw [hk, ht]; ring
  have hdiv : orderOf sporadicPrim6 ∣ 728 / q :=
    ⟨t, Nat.div_eq_of_eq_mul_right hqp.pos hmul⟩
  obtain ⟨s, hs⟩ := hdiv
  have h1 : sporadicPrim6 ^ (728 / q) = 1 := by
    rw [hs, pow_mul, pow_orderOf_eq_one, one_pow]
  exact hsub q hq_mem h1

/-- Order of `sporadicPrim4` in $\mathbb{F}_{3^4}^\times$ is $3^4 - 1 = 80$ (primitivity). -/
theorem orderOf_sporadicPrim4 : orderOf sporadicPrim4 = 80 := by
  have hne0 : sporadicPrim4 ≠ 0 := by
    intro h0
    have hr := equivGF34.injective (h0.trans (map_zero equivGF34).symm)
    exact root_trinom3_ne_zero irreducible_trinom4 hr
  have hunit : IsUnit sporadicPrim4 := hne0.isUnit
  have h80 : sporadicPrim4 ^ 80 = 1 := by
    have hcard : Fintype.card (GaloisField 3 4)ˣ = 80 := by
      rw [Fintype.card_units, ← Nat.card_eq_fintype_card, GaloisField.card 3 4 (by decide)]
      norm_num
    have hpow := pow_card_eq_one (x := hunit.unit)
    rw [hcard] at hpow
    simpa [Units.ext_iff] using hunit.unit_spec ▸ congrArg Units.val hpow
  have hrt : (AdjoinRoot.root (trinom3 2) : AdjoinRoot (trinom3 2)) =
      (coordEquiv 2).symm (⟨0, 1, 0, 0⟩ : Vec4).toFun := by
    have hvec : (Pi.single (1 : Fin 4) (1 : ZMod 3)) = (⟨0, 1, 0, 0⟩ : Vec4).toFun := by
      ext i; fin_cases i <;> decide
    rw [← hvec, ← coordEquiv_root 2, LinearEquiv.symm_apply_apply]
  have hp (bs : List Bool) (hk : (Vec4.powBits ⟨0, 1, 0, 0⟩ bs).c0 ≠ 1) :
      sporadicPrim4 ^ bitsVal bs ≠ 1 := by
    intro h1
    rw [sporadicPrim4, ← map_pow, hrt, ← map_one equivGF34] at h1
    have h2 := congrArg (coordEquiv 2) (equivGF34.injective h1)
    rw [coordEquiv4_powBits, coordEquiv_one 2] at h2
    exact hk (by simpa [Vec4.toFun] using congrFun h2 0)
  have h40 : sporadicPrim4 ^ 40 ≠ 1 := by
    have hb : bitsVal [false, false, false, true, false, true] = 40 := by decide
    rw [← hb]
    exact hp _ (by decide)
  have h16 : sporadicPrim4 ^ 16 ≠ 1 := by
    have hb : bitsVal [false, false, false, false, true] = 16 := by decide
    rw [← hb]
    exact hp _ (by decide)
  have hord_dvd : orderOf sporadicPrim4 ∣ 80 := orderOf_dvd_of_pow_eq_one h80
  by_contra hne
  have hlt : orderOf sporadicPrim4 < 80 := lt_of_le_of_ne (Nat.le_of_dvd (by decide) hord_dvd) hne
  obtain ⟨k, hk⟩ := hord_dvd
  have hk_ne1 : k ≠ 1 := by
    rintro rfl
    rw [mul_one] at hk
    exact hlt.ne hk.symm
  obtain ⟨q, hqp, hqk⟩ := Nat.exists_prime_and_dvd hk_ne1
  have hq80 : q ∣ 80 := dvd_trans hqk ⟨orderOf sporadicPrim4, by linarith⟩
  have hfac : 80 = 2 ^ 4 * 5 := by decide
  rw [hfac] at hq80
  have hq25 : q = 2 ∨ q = 5 := by
    rcases hqp.dvd_mul.mp hq80 with h2 | h5
    · left; exact (Nat.dvd_prime Nat.prime_two).mp (hqp.dvd_of_dvd_pow h2) |>.resolve_left
        hqp.ne_one
    · right; exact (Nat.dvd_prime (by decide : Nat.Prime 5)).mp h5 |>.resolve_left hqp.ne_one
  obtain ⟨t, ht⟩ := hqk
  rcases hq25 with rfl | rfl
  · have hdiv : 40 = orderOf sporadicPrim4 * t := by nlinarith
    exact h40 (by rw [hdiv, pow_mul, pow_orderOf_eq_one, one_pow])
  · have hdiv : 16 = orderOf sporadicPrim4 * t := by nlinarith
    exact h16 (by rw [hdiv, pow_mul, pow_orderOf_eq_one, one_pow])

end TraceMatricesAndPrimitives

end Papers.arxiv_2201_07113
