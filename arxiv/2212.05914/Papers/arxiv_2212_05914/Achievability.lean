/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiale Cheng, Nan Liu, Wei Kang, "On the
   Asymptotic Capacity of Information Theoretical Privacy-preserving Epidemiological Data
   Collection", arXiv:2212.05914, https://arxiv.org/abs/2212.05914, DOI:
   https://doi.org/10.3390/e25040625. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Determinant.CauchyVandermonde
public import Papers.arxiv_2212_05914.Defs


/-!
# Section V Achievability: Cross Subspace Alignment (CSA) Scheme when $E < N - 1$

This module formalizes Section V (*Proof of Theorem 1: Achievability when $E < N - 1$*, lines
356–586) of Jiale Cheng, Nan Liu, and Wei Kang (`arXiv:2212.05914v1`).

## Main declarations

* `Papers.«arxiv-2212.05914».csaDelta`, `Papers.«arxiv-2212.05914».csaUpload`,
  `Papers.«arxiv-2212.05914».csaServerStorage`, `Papers.«arxiv-2212.05914».csaQuery`,
  `Papers.«arxiv-2212.05914».csaAnswer`:
  CSA upload shares (Eq. (38)), server storage (Eqs. (39)–(40)), queries (Eq. (41)), and answers
  (Eqs. (42)–(43)).
* `Papers.«arxiv-2212.05914».csaInterferencePoly`,
  `Papers.«arxiv-2212.05914».csaInterferenceCoeff`,
  `Papers.«arxiv-2212.05914».csaAnswer_div_csaDelta_eq_mulVec_cauchyVandermonde`,
  `Papers.«arxiv-2212.05914».csaReconstruct`, `Papers.«arxiv-2212.05914».csaReconstruct_csaAnswer`:
  Cauchy–Vandermonde answer identity (Eq. (44)) and zero-error decodability.
* `Papers.«arxiv-2212.05914».csaShiftedVandermonde`,
  `Papers.«arxiv-2212.05914».isUnit_csaShiftedVandermonde`,
  `Papers.«arxiv-2212.05914».csa_user_privacy_servers`,
  `Papers.«arxiv-2212.05914».csa_collector_privacy_server`,
  `Papers.«arxiv-2212.05914».csa_user_privacy_collector`,
  `Papers.«arxiv-2212.05914».csaScheme`, `Papers.«arxiv-2212.05914».le_csaScheme_commRate`:
  shifted Vandermonde invertibility (Eq. (47)), proofs of all three privacy constraints
  (Eqs. (3), (13), (14)), complete `EpidemiologicalScheme` packaging, and achievable communication
  rate $\ge \frac{N - E - 1}{N}$ (Eq. (57)).

## Source correspondence

* Section V (*Achievability when $E < N - 1$*, `main.tex`,
  lines 356–586):
  - Eq. (38), Eqs. (39)–(40) -> `csaDelta`, `csaUpload`, `csaServerStorage`
  - Eq. (41), Eqs. (42)–(43) -> `csaQuery`, `csaAnswer`
  - Eq. (44), Eq. (45) -> `csaInterferencePoly`,
    `csaInterferenceCoeff`, `csaAnswer_div_csaDelta`,
    `csaAnswer_div_csaDelta_eq_mulVec_cauchyVandermonde`, `csaReconstruct`,
    `csaReconstruct_csaAnswer`
  - Eqs. (46)–(49) ->
    `csaShiftedVandermonde`, `isUnit_csaShiftedVandermonde`, `csa_user_privacy_servers`
  - Eqs. (50)–(51) -> `csa_collector_privacy_server`
  - Eqs. (52)–(56) -> `csa_user_privacy_collector`
  - Eq. (57) (lines 580–585) -> `csaScheme`, `csaScheme_decodingErrorProb_eq_zero`,
    `le_csaScheme_commRate`
-/

public section
noncomputable section
namespace Papers.arxiv_2212_05914
open scoped BigOperators ENNReal NNReal Matrix
open MeasureTheory ProbabilityTheory InformationTheory Finset Polynomial

/-! ### 1. CSA Encoding, Queries, Answers, and Cauchy–Vandermonde Decodability -/

section CSASchemeAlgebra
variable {F : Type*}
/-- The CSA normalization product $\Delta_n = \prod_{l=1}^L (\iota_l + \alpha_n)$ (line 359). -/
def csaDelta [CommSemiring F] {N L : ℕ} (α : Fin N → F) (ι : Fin L → F) (n : Fin N) : F :=
  ∏ l : Fin L, (ι l + α n)
/-- Whenever $\alpha_n + \iota_l \ne 0$ for all $n, l$, the product $\Delta_n$ is nonzero. -/
theorem csaDelta_ne_zero [Field F] {N L : ℕ} {α : Fin N → F} {ι : Fin L → F}
    (hαι : ∀ (n : Fin N) (l : Fin L), α n + ι l ≠ 0) (n : Fin N) : csaDelta α ι n ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun l _ ↦ by rw [add_comm]; exact hαι n l
/-- Uploaded share $D_{k,n} \in F^L$ from user $k$ to server $n$ (Eq. (38)). -/
def csaUpload [CommSemiring F] {N L E : ℕ} (α : Fin N → F) (ι : Fin L → F)
    (w_k : Fin L → F) (z_k : Fin L → Fin E → F) (n : Fin N) : Fin L → F :=
  fun l ↦ w_k l + ∑ e : Fin E, (ι l + α n) ^ (e.1 + 1) * z_k l e
theorem csaUpload_apply [CommSemiring F] {N L E : ℕ} (α : Fin N → F) (ι : Fin L → F)
    (w_k : Fin L → F) (z_k : Fin L → Fin E → F) (n : Fin N) (l : Fin L) :
    csaUpload α ι w_k z_k n l = w_k l + ∑ e : Fin E, (ι l + α n) ^ (e.1 + 1) * z_k l e := by
  rfl
/-- Total content $D_n \in F^{L \times K}$ stored at server $n$ (Eqs. (39)–(40)). -/
def csaServerStorage [CommSemiring F] {K N L E : ℕ} (α : Fin N → F) (ι : Fin L → F)
    (w : Fin K → Fin L → F) (z : Fin K → Fin L → Fin E → F) (n : Fin N) : Fin L → Fin K → F :=
  fun l k ↦ csaUpload α ι (w k) (z k) n l
theorem csaServerStorage_apply [CommSemiring F] {K N L E : ℕ} (α : Fin N → F) (ι : Fin L → F)
    (w : Fin K → Fin L → F) (z : Fin K → Fin L → Fin E → F) (n : Fin N) (l : Fin L) (k : Fin K) :
    csaServerStorage α ι w z n l k = csaUpload α ι (w k) (z k) n l := by rfl
/-- Query $Q_n^{\mathbf{f}} \in F^{L \times K}$ sent to server $n$ (Eq. (41)). -/
def csaQuery [Field F] {K N L : ℕ} (α : Fin N → F) (ι : Fin L → F)
    (f : Fin K → F) (z' : Fin L → Fin K → F) (n : Fin N) : Fin L → Fin K → F :=
  fun l k ↦ (csaDelta α ι n / (ι l + α n)) * (f k + (ι l + α n) * z' l k)
theorem csaQuery_apply [Field F] {K N L : ℕ} (α : Fin N → F) (ι : Fin L → F)
    (f : Fin K → F) (z' : Fin L → Fin K → F) (n : Fin N) (l : Fin L) (k : Fin K) :
    csaQuery α ι f z' n l k =
      (csaDelta α ι n / (ι l + α n)) * (f k + (ι l + α n) * z' l k) := by rfl
/-- Answer $A_n^{\mathbf{f}} = D_n \cdot Q_n^{\mathbf{f}} \in F$ returned by server $n$
(Eqs. (42)–(43)). -/
def csaAnswer [Field F] {K N L E : ℕ} (α : Fin N → F) (ι : Fin L → F) (w : Fin K → Fin L → F)
    (z : Fin K → Fin L → Fin E → F) (f : Fin K → F) (z' : Fin L → Fin K → F) (n : Fin N) : F :=
  ∑ l : Fin L, ∑ k : Fin K, csaServerStorage α ι w z n l k * csaQuery α ι f z' n l k
theorem csaAnswer_def [Field F] {K N L E : ℕ} (α : Fin N → F) (ι : Fin L → F)
    (w : Fin K → Fin L → F) (z : Fin K → Fin L → Fin E → F)
    (f : Fin K → F) (z' : Fin L → Fin K → F) (n : Fin N) :
    csaAnswer α ι w z f z' n =
      ∑ l : Fin L, ∑ k : Fin K, csaServerStorage α ι w z n l k * csaQuery α ι f z' n l k := by rfl
/-- Degree-$\le E$ interference polynomial in $F[X]$ for $A_n^{\mathbf{f}} / \Delta_n$
(Eqs. (43)–(44)). -/
def csaInterferencePoly [CommRing F] {K L E : ℕ} (ι : Fin L → F) (w : Fin K → Fin L → F)
    (z : Fin K → Fin L → Fin E → F) (f : Fin K → F) (z' : Fin L → Fin K → F) : F[X] :=
  ∑ l : Fin L, ∑ k : Fin K, (Polynomial.C (w k l * z' l k) +
    ∑ e : Fin E, (Polynomial.C (ι l) + Polynomial.X) ^ e.1 * Polynomial.C (z k l e * f k) +
    ∑ e : Fin E, (Polynomial.C (ι l) + Polynomial.X) ^ (e.1 + 1) *
      Polynomial.C (z k l e * z' l k))
/-- Coefficient $I_e$ of $\alpha_n^e$ in the interference polynomial (Eq. (44)). -/
def csaInterferenceCoeff [CommRing F] {K L E : ℕ} (ι : Fin L → F) (w : Fin K → Fin L → F)
    (z : Fin K → Fin L → Fin E → F) (f : Fin K → F) (z' : Fin L → Fin K → F)
    (e : Fin (E + 1)) : F := (csaInterferencePoly ι w z f z').coeff e.1
private theorem eval_finset_sum [CommSemiring F] {ι : Type*} (s : Finset ι) (g : ι → F[X]) (x : F) :
    (∑ i ∈ s, g i).eval x = ∑ i ∈ s, (g i).eval x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Polynomial.eval_add, ih, Finset.sum_insert ha]
private theorem natDegree_C_add_X_pow_mul_C_le [CommRing F] (a b : F) (m : ℕ) :
    ((Polynomial.C a + Polynomial.X) ^ m * Polynomial.C b).natDegree ≤ m := by
  refine (Polynomial.natDegree_mul_C_le _ _).trans (Polynomial.natDegree_pow_le.trans ?_)
  have h1 : (Polynomial.C a + Polynomial.X).natDegree ≤ 1 :=
    (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) Polynomial.natDegree_X_le)
  simpa using Nat.mul_le_mul_left m h1
/-- The interference polynomial `csaInterferencePoly` has `natDegree ≤ E`. -/
theorem natDegree_csaInterferencePoly_le [CommRing F] {K L E : ℕ} (ι : Fin L → F)
    (w : Fin K → Fin L → F) (z : Fin K → Fin L → Fin E → F)
    (f : Fin K → F) (z' : Fin L → Fin K → F) :
    (csaInterferencePoly ι w z f z').natDegree ≤ E := by
  dsimp [csaInterferencePoly]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun l _ ↦
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ ↦
      (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · refine (Polynomial.natDegree_add_le _ _).trans
      (max_le ((Polynomial.natDegree_C (w k l * z' l k)).trans_le (Nat.zero_le E)) ?_)
    exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun e _ ↦
      (natDegree_C_add_X_pow_mul_C_le _ _ _).trans (Nat.le_of_lt e.isLt)
  · exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun e _ ↦
      (natDegree_C_add_X_pow_mul_C_le _ _ _).trans e.isLt
/-- Evaluating `csaInterferencePoly` at $x \in F$ expands into $\sum_{e=0}^E x^e I_e$. -/
theorem eval_csaInterferencePoly [CommRing F] {K L E : ℕ} (ι : Fin L → F) (w : Fin K → Fin L → F)
    (z : Fin K → Fin L → Fin E → F) (f : Fin K → F) (z' : Fin L → Fin K → F) (x : F) :
    (csaInterferencePoly ι w z f z').eval x =
      ∑ e : Fin (E + 1), x ^ (e : ℕ) * csaInterferenceCoeff ι w z f z' e := by
  rw [Polynomial.eval_eq_sum_range'
    (Nat.lt_succ_of_le (natDegree_csaInterferencePoly_le ι w z f z')), ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun e _ ↦ by rw [mul_comm, csaInterferenceCoeff]
/-- Partial-fraction and polynomial decomposition of $A_n^{\mathbf{f}} / \Delta_n$ (Eqs.
(43)–(44)). -/
theorem csaAnswer_div_csaDelta [Field F] {K N L E : ℕ} {α : Fin N → F} {ι : Fin L → F}
    (hαι : ∀ n l, α n + ι l ≠ 0) (w : Fin K → Fin L → F) (z : Fin K → Fin L → Fin E → F)
    (f : Fin K → F) (z' : Fin L → Fin K → F) (n : Fin N) :
    csaAnswer α ι w z f z' n / csaDelta α ι n =
      (∑ l : Fin L, (α n + ι l)⁻¹ * linearCombMsg f w l) +
        ∑ e : Fin (E + 1), α n ^ (e : ℕ) * csaInterferenceCoeff ι w z f z' e := by
  have hΔ : csaDelta α ι n ≠ 0 := csaDelta_ne_zero hαι n
  have hlm : ∀ l, linearCombMsg f w l = ∑ k : Fin K, f k * w k l := fun _ ↦ rfl
  rw [← eval_csaInterferencePoly ι w z f z' (α n)]
  dsimp [csaAnswer, csaServerStorage, csaUpload, csaQuery, csaInterferencePoly]
  simp_rw [hlm, eval_finset_sum, Polynomial.eval_add, eval_finset_sum, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
    Finset.sum_div, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  set a : F := ι l + α n; have ha : a ≠ 0 := by dsimp [a]; rw [add_comm]; exact hαι n l
  rw [show α n + ι l = a from add_comm _ _]
  have hq : (csaDelta α ι n / a) * (f k + a * z' l k) / csaDelta α ι n = a⁻¹ * f k + z' l k := by
    field_simp
  rw [mul_div_assoc, hq, add_mul, mul_add, mul_add, Finset.sum_mul, Finset.sum_mul]
  have hpow : ∀ e : Fin E, a ^ (e.1 + 1) * z k l e * (a⁻¹ * f k) =
      a ^ e.1 * (z k l e * f k) := fun e ↦ by rw [pow_succ]; field_simp
  have hpow2 : ∀ e : Fin E, a ^ (e.1 + 1) * z k l e * z' l k =
      a ^ (e.1 + 1) * (z k l e * z' l k) := fun e ↦ mul_assoc _ _ _
  simp_rw [hpow, hpow2]; ring
/-- **Cauchy–Vandermonde matrix equation** (Eq. (44)) for $N = L + (E + 1)$. -/
theorem csaAnswer_div_csaDelta_eq_mulVec_cauchyVandermonde [Field F] {K L E : ℕ}
    {α : Fin (L + (E + 1)) → F} {ι : Fin L → F} (hαι : ∀ n l, α n + ι l ≠ 0)
    (w : Fin K → Fin L → F) (z : Fin K → Fin L → Fin E → F)
    (f : Fin K → F) (z' : Fin L → Fin K → F) :
    (fun i : Fin (L + (E + 1)) ↦ csaAnswer α ι w z f z' i / csaDelta α ι i) =
      (Matrix.cauchyVandermonde α ι).mulVec
        (Fin.addCases (linearCombMsg f w) (csaInterferenceCoeff ι w z f z')) := by
  ext i; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_add, csaAnswer_div_csaDelta hαι]; simp
/-- CSA data collector reconstruction map via $(\mathrm{CV}(\alpha, \iota))^{-1}$ (Eqs.
(44)–(45)). -/
def csaReconstruct [Field F] {L E : ℕ} (α : Fin (L + (E + 1)) → F) (ι : Fin L → F)
    (ans : Fin (L + (E + 1)) → F) : Fin L → F :=
  fun l ↦ ((Matrix.cauchyVandermonde α ι)⁻¹.mulVec (fun i ↦ ans i / csaDelta α ι i))
    (Fin.castAdd (E + 1) l)
theorem csaReconstruct_apply [Field F] {L E : ℕ} (α : Fin (L + (E + 1)) → F) (ι : Fin L → F)
    (ans : Fin (L + (E + 1)) → F) (l : Fin L) :
    csaReconstruct α ι ans l =
      ((Matrix.cauchyVandermonde α ι)⁻¹.mulVec (fun i ↦ ans i / csaDelta α ι i))
        (Fin.castAdd (E + 1) l) := by rfl
/-- **Zero-error decodability of the CSA scheme** (Section V, lines 460–491). -/
theorem csaReconstruct_csaAnswer [Field F] {K L E : ℕ} {α : Fin (L + (E + 1)) → F} {ι : Fin L → F}
    (hαι : ∀ n l, α n + ι l ≠ 0) (hα : Function.Injective α) (hι : Function.Injective ι)
    (w : Fin K → Fin L → F) (z : Fin K → Fin L → Fin E → F)
    (f : Fin K → F) (z' : Fin L → Fin K → F) :
    csaReconstruct α ι (csaAnswer α ι w z f z') = linearCombMsg f w := by
  ext l; dsimp [csaReconstruct]
  rw [csaAnswer_div_csaDelta_eq_mulVec_cauchyVandermonde hαι, Matrix.mulVec_mulVec]
  have hunit : IsUnit (Matrix.cauchyVandermonde α ι).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_cauchyVandermonde hαι hα hι)
  rw [Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec, Fin.addCases_left]
/-- Projected component $\tilde{z}'_l(k) = z'_{l,k} - (z'_{l,k_0} / f_{k_0}) f_k$. -/
private def csaProjZ' [Field F] {K : ℕ} (f : Fin K → F) (k₀ : Fin K)
    (z'_l : Fin K → F) : Fin K → F := fun k ↦ z'_l k - (z'_l k₀ / f k₀) * f k
/-- Existence of a dual masking vector $u \in F^K$ orthogonal to $z'_l$ canceling interference. -/
private theorem exists_csaMaskVec [Field F] {K : ℕ} {f : Fin K → F} {k₀ : Fin K}
    (hfk₀ : f k₀ ≠ 0) (z'_l : Fin K → F) :
    ∃ u : Fin K → F, (∑ k : Fin K, u k * z'_l k) = 0 ∧
      ∀ w_l : Fin K → F, (∑ k : Fin K, w_l k * z'_l k) -
        (∑ j : Fin K, w_l j * csaProjZ' f k₀ z'_l j) * (∑ k : Fin K, u k * f k) =
          (z'_l k₀ / f k₀) * (∑ k : Fin K, f k * w_l k) := by
  classical
  have hdecomp : ∀ w_l : Fin K → F, (∑ k : Fin K, w_l k * z'_l k) =
      (z'_l k₀ / f k₀) * (∑ k : Fin K, f k * w_l k) +
        ∑ j : Fin K, w_l j * csaProjZ' f k₀ z'_l j := fun w_l ↦ by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by dsimp [csaProjZ']; ring
  by_cases h : ∃ k₁ : Fin K, csaProjZ' f k₀ z'_l k₁ ≠ 0
  · set k₁ := Classical.choose h; have hk₁ : csaProjZ' f k₀ z'_l k₁ ≠ 0 := Classical.choose_spec h
    set c₁ := -(z'_l k₀ / (f k₀ * csaProjZ' f k₀ z'_l k₁)); set c₀ := (1 - c₁ * f k₁) / f k₀
    refine ⟨Pi.single k₀ c₀ + Pi.single k₁ c₁, ?_, fun w_l ↦ ?_⟩
    · simp_rw [Pi.add_apply, add_mul, Finset.sum_add_distrib, Pi.single_apply, ite_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have hz1 : z'_l k₁ = csaProjZ' f k₀ z'_l k₁ + (z'_l k₀ / f k₀) * f k₁ := by
        dsimp [csaProjZ']; ring
      rw [hz1]; dsimp [c₀, c₁]; field_simp; ring
    · rw [hdecomp w_l]
      have hdot_f : (∑ k : Fin K, (Pi.single k₀ c₀ + Pi.single k₁ c₁ : Fin K → F) k * f k) = 1 := by
        simp_rw [Pi.add_apply, add_mul, Finset.sum_add_distrib, Pi.single_apply, ite_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        dsimp [c₀]; rw [div_mul_cancel₀ _ hfk₀]; ring
      rw [hdot_f]; ring
  · simp only [not_exists, not_not] at h; refine ⟨0, by simp, fun w_l ↦ ?_⟩
    rw [hdecomp w_l, show (∑ j : Fin K, w_l j * csaProjZ' f k₀ z'_l j) = 0 from
      Finset.sum_eq_zero fun j _ ↦ by rw [h j, mul_zero]]; simp
end CSASchemeAlgebra

/-! ### 2. Shifted Vandermonde Matrix (Eq. (47)) -/

section ShiftedVandermonde
variable {F : Type*}
/-- The $E \times E$ shifted Vandermonde matrix $V_E(x)_{r, e} = x_r^{e + 1}$ (Eq. (47)). -/
def csaShiftedVandermonde [CommSemiring F] {E : ℕ} (x : Fin E → F) : Matrix (Fin E) (Fin E) F :=
  Matrix.of fun r e ↦ x r ^ (e.1 + 1)
@[simp]
theorem csaShiftedVandermonde_apply [CommSemiring F] {E : ℕ} (x : Fin E → F) (r e : Fin E) :
    csaShiftedVandermonde x r e = x r ^ (e.1 + 1) := by rfl
/-- Factorization $V_E(x) = \mathrm{diag}(x) \cdot \mathrm{Vandermonde}(x)$ (Eq. (47)). -/
theorem csaShiftedVandermonde_eq_diagonal_mul_vandermonde [CommRing F] {E : ℕ} (x : Fin E → F) :
    csaShiftedVandermonde x = Matrix.diagonal x * Matrix.vandermonde x := by
  ext r e; rw [csaShiftedVandermonde_apply, Matrix.diagonal_mul, Matrix.vandermonde_apply,
    pow_succ']
/-- Whenever all nodes $x_r$ are nonzero and distinct, $\det(V_E(x)) \ne 0$. -/
theorem det_csaShiftedVandermonde_ne_zero [Field F] {E : ℕ} {x : Fin E → F}
    (hx0 : ∀ r, x r ≠ 0) (hx : Function.Injective x) : (csaShiftedVandermonde x).det ≠ 0 := by
  rw [csaShiftedVandermonde_eq_diagonal_mul_vandermonde, Matrix.det_mul, Matrix.det_diagonal,
    Matrix.det_vandermonde]
  refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun r _ ↦ hx0 r)
    (Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦
      sub_ne_zero.mpr (hx.ne (Finset.mem_Ioi.mp hj).ne'))
/-- Whenever all nodes $x_r$ are nonzero and distinct, $V_E(x)$ is invertible (`IsUnit`). -/
theorem isUnit_csaShiftedVandermonde [Field F] {E : ℕ} {x : Fin E → F}
    (hx0 : ∀ r, x r ≠ 0) (hx : Function.Injective x) : IsUnit (csaShiftedVandermonde x) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (det_csaShiftedVandermonde_ne_zero hx0 hx))
/-- Matrix form of the user upload shares across $E$ servers (Eq. (47)). -/
theorem csaUpload_eq_add_mulVec_csaShiftedVandermonde [CommSemiring F] {N L E : ℕ}
    (α : Fin N → F) (ι : Fin L → F) (w_k : Fin L → F) (z_k : Fin L → Fin E → F)
    (η : Fin E → Fin N) (l : Fin L) :
    (fun r : Fin E ↦ csaUpload α ι w_k z_k (η r) l) =
      (fun _ ↦ w_k l) + (csaShiftedVandermonde (fun r ↦ ι l + α (η r))).mulVec (z_k l) := by
  ext r; simp [csaUpload, csaShiftedVandermonde, Matrix.mulVec, dotProduct]
end ShiftedVandermonde

/-! ### 3. Uniform Probability Space Calculus and CSA Privacy Proofs -/

section UniformSpaceHelpers
variable {Ω : Type*} [Fintype Ω] [Nonempty Ω] [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
private theorem shannonEntropyRVReal_id_uniformFintype :
    shannonEntropyRVReal (id : Ω → Ω) (PMF.uniformFintype Ω).toMeasure =
      Real.log (Fintype.card Ω) := by
  rw [shannonEntropyRVReal_def, Measure.map_id, shannonEntropyReal_eq_log_card_iff]; intro ω
  rw [(PMF.uniformFintype Ω).toMeasure_apply_singleton ω (measurableSet_singleton ω),
    PMF.uniformFintype_apply]
/-- A first-projection factor $g : \Omega \to Y$ of a bijection $\Omega \simeq Y \times Z$ on a
finite uniform probability space has maximum Shannon entropy $\ln |Y|$. -/
theorem shannonEntropyRVReal_of_prod_equiv {Y Z : Type*} [Fintype Y] [Finite Z]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (e : Ω ≃ Y × Z) {g : Ω → Y} (hg : ∀ ω, (e ω).1 = g ω) :
    shannonEntropyRVReal g (PMF.uniformFintype Ω).toMeasure = Real.log (Fintype.card Y) := by
  cases nonempty_fintype Z; let _ : MeasurableSpace Z := ⊤
  have _ : MeasurableSingletonClass Z := ⟨fun _ ↦ trivial⟩
  let eM : Ω ≃ᵐ Y × Z := ⟨e, Measurable.of_discrete, Measurable.of_discrete⟩
  have hneY : Nonempty Y := Nonempty.map (fun ω ↦ (e ω).1) ‹Nonempty Ω›
  have hneZ : Nonempty Z := Nonempty.map (fun ω ↦ (e ω).2) ‹Nonempty Ω›
  have hlog : Real.log (Fintype.card Ω) =
      Real.log (Fintype.card Y) + Real.log (Fintype.card Z) := by
    rw [Fintype.card_congr e, Fintype.card_prod, Nat.cast_mul, Real.log_mul
      (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  have heq : shannonEntropyRVReal eM (PMF.uniformFintype Ω).toMeasure = Real.log (Fintype.card Ω) :=
    (shannonEntropyRVReal_comp_equiv eM (U := id)
      Measurable.of_discrete.aemeasurable).trans shannonEntropyRVReal_id_uniformFintype
  have hsub : shannonEntropyRVReal eM (PMF.uniformFintype Ω).toMeasure ≤
      shannonEntropyRVReal g (PMF.uniformFintype Ω).toMeasure +
        shannonEntropyRVReal (fun ω ↦ (eM ω).2) (PMF.uniformFintype Ω).toMeasure := by
    rw [← show (fun ω ↦ (eM ω).1) = g from funext hg]
    exact shannonEntropyRVReal_prod_le_add Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable
  have hle1 := shannonEntropyReal_le_log_card ((PMF.uniformFintype Ω).toMeasure.map g)
  have hle2 :=
    shannonEntropyReal_le_log_card ((PMF.uniformFintype Ω).toMeasure.map fun ω ↦ (eM ω).2)
  rw [shannonEntropyRVReal_def, shannonEntropyRVReal_def, shannonEntropyRVReal_def] at hsub
  rw [shannonEntropyRVReal_def] at heq ⊢; linarith
/-- If $e : \Omega \simeq (Y_1 \times Y_2) \times Z$ has first component $(U, V)$, then
$I_q(U; V) = 0$ under `(PMF.uniformFintype Ω).toMeasure`. -/
theorem qaryMutualInfo_eq_zero_of_prod_equiv (F : Type*) [Fintype F]
    {Y₁ Y₂ Z : Type*} [Finite Y₁] [Finite Y₂] [Finite Z]
    [MeasurableSpace Y₁] [MeasurableSingletonClass Y₁]
    [MeasurableSpace Y₂] [MeasurableSingletonClass Y₂]
    (e : Ω ≃ (Y₁ × Y₂) × Z) {U : Ω → Y₁} {V : Ω → Y₂} (hUV : ∀ ω, (e ω).1 = (U ω, V ω)) :
    qaryMutualInfo F U V (PMF.uniformFintype Ω).toMeasure = 0 := by
  cases nonempty_fintype Y₁; cases nonempty_fintype Y₂; cases nonempty_fintype Z
  have hne1 : Nonempty Y₁ := Nonempty.map U ‹Nonempty Ω›
  have hne2 : Nonempty Y₂ := Nonempty.map V ‹Nonempty Ω›
  have hJoint : shannonEntropyRVReal (fun ω ↦ (U ω, V ω)) (PMF.uniformFintype Ω).toMeasure =
      Real.log (Fintype.card Y₁) + Real.log (Fintype.card Y₂) := by
    rw [shannonEntropyRVReal_of_prod_equiv e hUV, Fintype.card_prod, Nat.cast_mul, Real.log_mul
      (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  have hU : shannonEntropyRVReal U (PMF.uniformFintype Ω).toMeasure = Real.log (Fintype.card Y₁) :=
    shannonEntropyRVReal_of_prod_equiv (e.trans (Equiv.prodAssoc Y₁ Y₂ Z)) fun ω ↦ by
      simpa using congrArg Prod.fst (hUV ω)
  have hV : shannonEntropyRVReal V (PMF.uniformFintype Ω).toMeasure = Real.log (Fintype.card Y₂) :=
    shannonEntropyRVReal_of_prod_equiv
      (e.trans (((Equiv.prodComm Y₁ Y₂).prodCongr (Equiv.refl Z)).trans
        (Equiv.prodAssoc Y₂ Y₁ Z))) fun ω ↦ by simpa using congrArg Prod.snd (hUV ω)
  have hchain := qaryEntropy_prod_eq_right F U V (PMF.uniformFintype Ω).toMeasure
  have hmi := qaryMutualInfo_eq_sub_qaryCondEntropy F U V (PMF.uniformFintype Ω).toMeasure
  change shannonEntropyRVReal (fun ω ↦ (U ω, V ω)) (PMF.uniformFintype Ω).toMeasure /
    Real.log (Fintype.card F) =
    shannonEntropyRVReal V (PMF.uniformFintype Ω).toMeasure / Real.log (Fintype.card F) +
      qaryCondEntropy F U V (PMF.uniformFintype Ω).toMeasure at hchain
  change qaryMutualInfo F U V (PMF.uniformFintype Ω).toMeasure =
    shannonEntropyRVReal U (PMF.uniformFintype Ω).toMeasure / Real.log (Fintype.card F) -
      qaryCondEntropy F U V (PMF.uniformFintype Ω).toMeasure at hmi
  rw [hJoint, hV] at hchain; rw [hU] at hmi
  linarith [add_div (Real.log (Fintype.card Y₁)) (Real.log (Fintype.card Y₂))
    (Real.log (Fintype.card F))]
/-- Any bijection $\sigma : \Omega \simeq \Omega$ preserves pushforward distributions under
`(PMF.uniformFintype Ω).toMeasure`. -/
theorem map_uniformFintype_comp_equiv {Y : Type*} [MeasurableSpace Y] (σ : Ω ≃ Ω) (g : Ω → Y) :
    ((PMF.uniformFintype Ω).toMeasure).map (g ∘ σ) = ((PMF.uniformFintype Ω).toMeasure).map g := by
  have hpmf : (PMF.uniformFintype Ω).map σ = PMF.uniformFintype Ω := by
    ext ω; rw [PMF.map_apply, PMF.uniformFintype_apply]; simp_rw [PMF.uniformFintype_apply]
    rw [tsum_eq_single (σ.symm ω)]; · simp
    intro x hx; have hne : ω ≠ σ x := fun h ↦ hx (by rw [h, Equiv.symm_apply_apply]); simp [hne]
  have hmeas : ((PMF.uniformFintype Ω).toMeasure).map σ = (PMF.uniformFintype Ω).toMeasure := by
    rw [(PMF.uniformFintype Ω).toMeasure_map σ Measurable.of_discrete, hpmf]
  rw [← Measure.map_map Measurable.of_discrete Measurable.of_discrete, hmeas]
end UniformSpaceHelpers

/-! ### 4. Complete CSA Epidemiological Data Collection Scheme (Section V) -/

section CSAScheme
variable (F : Type*) [Field F] [Fintype F] [MeasurableSpace F] [MeasurableSingletonClass F]
/-- Canonical finite sample space $\Omega = (F^L)^K \times (F^{L \times E})^K \times F^{L \times K}$
for user messages $W$, user noises $Z$, and collector randomness $Z'$. -/
abbrev csaSampleSpace (K L E : ℕ) : Type _ :=
  (Fin K → Fin L → F) × (Fin K → Fin L → Fin E → F) × (Fin L → Fin K → F)
/-- Canonical uniform probability measure on `csaSampleSpace F K L E`. -/
irreducible_def csaMeasure (K L E : ℕ) : Measure (csaSampleSpace F K L E) :=
  (PMF.uniformFintype (csaSampleSpace F K L E)).toMeasure
instance instIsProbabilityMeasureCsaMeasure (K L E : ℕ) :
    IsProbabilityMeasure (csaMeasure F K L E) := by
  rw [csaMeasure_def]; exact PMF.toMeasure.isProbabilityMeasure _
variable {F}
omit [Fintype F] [MeasurableSpace F] [MeasurableSingletonClass F] in
/-- Bijective reparametrization of the CSA sample space isolating uploaded shares on any size-$E$
server subset $T$ independently of user messages $W$ and collector randomness $Z'$. -/
theorem exists_csa_server_reparam {K N L E : ℕ} {α : Fin N → F} {ι : Fin L → F}
    (hαι : ∀ n l, α n + ι l ≠ 0) (hα : Function.Injective α)
    (T : Finset (Fin N)) (hTcard : T.card = E) :
    ∃ e : csaSampleSpace F K L E ≃
        ((Fin K × ↥T → Fin L → F) × (Fin K → Fin L → F)) × (Fin L → Fin K → F),
      ∀ ω, e ω = ((fun p ↦ csaUpload α ι (ω.1 p.1) (ω.2.1 p.1) p.2.1, ω.1), ω.2.2) := by
  classical
  let σT : Fin E ≃ ↥T := (Fintype.equivFinOfCardEq (by simp [hTcard])).symm
  let x : Fin L → Fin E → F := fun l r ↦ ι l + α (σT r).1
  have hx_unit : ∀ l : Fin L, IsUnit (csaShiftedVandermonde (x l)).det := fun l ↦
    isUnit_iff_ne_zero.mpr (det_csaShiftedVandermonde_ne_zero
      (fun r ↦ by dsimp [x]; rw [add_comm]; exact hαι (σT r).1 l)
      (fun r₁ r₂ h ↦ σT.injective (Subtype.ext (hα (add_left_cancel h)))))
  let V : Fin L → Matrix (Fin E) (Fin E) F := fun l ↦ csaShiftedVandermonde (x l)
  refine ⟨
    { toFun := fun ω ↦ ((fun p ↦ csaUpload α ι (ω.1 p.1) (ω.2.1 p.1) p.2.1, ω.1), ω.2.2)
      invFun := fun q ↦
        (q.1.2, fun k l ↦ (V l)⁻¹.mulVec (fun r ↦ q.1.1 (k, σT r) l - q.1.2 k l), q.2)
      left_inv := fun ⟨w, z, z'⟩ ↦ by
        ext1; · rfl
        ext1; · (funext k l; dsimp only
                 have h1 : (fun r : Fin E ↦ csaUpload α ι (w k) (z k) (σT r).1 l - w k l) =
                     (V l).mulVec (z k l) := by
                   ext r; simp [csaUpload, V, x, csaShiftedVandermonde, Matrix.mulVec, dotProduct]
                 rw [h1, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (hx_unit l),
                   Matrix.one_mulVec])
        · rfl
      right_inv := fun ⟨⟨d, w⟩, z'⟩ ↦ by
        ext1
        · ext1
          · funext ⟨k, t⟩ l; dsimp only
            have h1 := csaUpload_eq_add_mulVec_csaShiftedVandermonde α ι (w k)
              (fun l' ↦ (V l')⁻¹.mulVec (fun r ↦ d (k, σT r) l' - w k l')) (fun r ↦ (σT r).1) l
            have h1t := congrFun h1 (σT.symm t)
            simp only [Equiv.apply_symm_apply, Pi.add_apply] at h1t
            rw [h1t, Matrix.mulVec_mulVec]
            change w k l + (((V l) * (V l)⁻¹).mulVec
              (fun r ↦ d (k, σT r) l - w k l)) (σT.symm t) = d (k, t) l
            rw [Matrix.mul_nonsing_inv _ (hx_unit l), Matrix.one_mulVec]; simp
          · rfl
        · rfl }, fun _ ↦ rfl⟩
/-- **User privacy against $E$ colluding servers** (Eq. (3), Eqs. (46)–(49)). -/
theorem csa_user_privacy_servers {K N L E : ℕ} (hEN : E ≤ N) {α : Fin N → F} {ι : Fin L → F}
    (hαι : ∀ n l, α n + ι l ≠ 0) (hα : Function.Injective α)
    (S : Finset (Fin N)) (hS : S.card ≤ E) :
    qaryMutualInfo F (fun (ω : csaSampleSpace F K L E) (p : Fin K × ↥S) ↦
      csaUpload α ι (ω.1 p.1) (ω.2.1 p.1) p.2.1) (fun ω ↦ ω.1) (csaMeasure F K L E) = 0 := by
  classical
  obtain ⟨T, hST, hTcard⟩ := Finset.exists_superset_card_eq hS (by simpa using hEN)
  have hT_zero : qaryMutualInfo F (fun (ω : csaSampleSpace F K L E) (p : Fin K × ↥T) ↦
      csaUpload α ι (ω.1 p.1) (ω.2.1 p.1) p.2.1) (fun ω ↦ ω.1) (csaMeasure F K L E) = 0 := by
    obtain ⟨e, he⟩ := exists_csa_server_reparam (K := K) hαι hα T hTcard
    rw [csaMeasure_def]
    exact qaryMutualInfo_eq_zero_of_prod_equiv F e fun ω ↦ congrArg Prod.fst (he ω)
  let DS := fun (ω : csaSampleSpace F K L E) (p : Fin K × ↥S) ↦
    csaUpload α ι (ω.1 p.1) (ω.2.1 p.1) p.2.1
  let DT := fun (ω : csaSampleSpace F K L E) (p : Fin K × ↥T) ↦
    csaUpload α ι (ω.1 p.1) (ω.2.1 p.1) p.2.1
  let W := fun (ω : csaSampleSpace F K L E) ↦ ω.1
  let proj : (Fin K × ↥T → Fin L → F) → (Fin K × ↥S → Fin L → F) :=
    fun d p ↦ d (p.1, ⟨p.2.1, hST p.2.2⟩)
  have hle1 : qaryCondEntropy F W DT (csaMeasure F K L E) ≤
      qaryCondEntropy F W DS (csaMeasure F K L E) :=
    qaryCondEntropy_le_comp_right F W DT proj (csaMeasure F K L E)
  linarith [qaryCondEntropy_le_qaryEntropy F W DS (csaMeasure F K L E),
    qaryMutualInfo_eq_sub_qaryCondEntropy F DT W (csaMeasure F K L E),
    qaryMutualInfo_eq_sub_qaryCondEntropy F W DT (csaMeasure F K L E),
    qaryEntropy_prod_eq_right F DT W (csaMeasure F K L E),
    qaryEntropy_prod_eq_left F DT W (csaMeasure F K L E),
    qaryMutualInfo_eq_sub_qaryCondEntropy F W DS (csaMeasure F K L E),
    qaryMutualInfo_eq_sub_qaryCondEntropy F DS W (csaMeasure F K L E),
    qaryEntropy_prod_eq_right F DS W (csaMeasure F K L E),
    qaryEntropy_prod_eq_left F DS W (csaMeasure F K L E)]
/-- **Data-collector privacy against non-colluding servers** (Eq. (14), Eqs. (50)–(51)). -/
theorem csa_collector_privacy_server {K N L E : ℕ}
    {α : Fin N → F} {ι : Fin L → F} (hαι : ∀ n l, α n + ι l ≠ 0) (n : Fin N) (f f' : Fin K → F) :
    (csaMeasure F K L E).map (fun ω ↦ (csaAnswer α ι ω.1 ω.2.1 f ω.2.2 n, csaQuery α ι f ω.2.2 n,
      ω.1, fun k m ↦ csaUpload α ι (ω.1 k) (ω.2.1 k) m)) =
    (csaMeasure F K L E).map (fun ω ↦ (csaAnswer α ι ω.1 ω.2.1 f' ω.2.2 n, csaQuery α ι f' ω.2.2 n,
      ω.1, fun k m ↦ csaUpload α ι (ω.1 k) (ω.2.1 k) m)) := by
  let σ : csaSampleSpace F K L E ≃ csaSampleSpace F K L E :=
    { toFun := fun ω ↦ (ω.1, ω.2.1, fun l k ↦ ω.2.2 l k + (ι l + α n)⁻¹ * (f' k - f k))
      invFun := fun ω ↦ (ω.1, ω.2.1, fun l k ↦ ω.2.2 l k + (ι l + α n)⁻¹ * (f k - f' k))
      left_inv := fun ⟨w, z, z'⟩ ↦ by ext1 <;> [rfl; (ext1 <;> [rfl; (ext l k; ring)])]
      right_inv := fun ⟨w, z, z'⟩ ↦ by ext1 <;> [rfl; (ext1 <;> [rfl; (ext l k; ring)])] }
  have hQ : ∀ ω : csaSampleSpace F K L E,
      csaQuery α ι f (σ ω).2.2 n = csaQuery α ι f' ω.2.2 n := fun ω ↦ by
    ext l k; dsimp [csaQuery, σ]; have ha : ι l + α n ≠ 0 := by rw [add_comm]; exact hαι n l
    field_simp; ring
  have hA : ∀ ω : csaSampleSpace F K L E, csaAnswer α ι (σ ω).1 (σ ω).2.1 f (σ ω).2.2 n =
      csaAnswer α ι ω.1 ω.2.1 f' ω.2.2 n := fun ω ↦ by dsimp [csaAnswer]; simp_rw [hQ ω]; rfl
  let g := fun (ω : csaSampleSpace F K L E) ↦ (csaAnswer α ι ω.1 ω.2.1 f ω.2.2 n,
    csaQuery α ι f ω.2.2 n, ω.1, fun k m ↦ csaUpload α ι (ω.1 k) (ω.2.1 k) m)
  have hcomp : (fun (ω : csaSampleSpace F K L E) ↦ (csaAnswer α ι ω.1 ω.2.1 f' ω.2.2 n,
      csaQuery α ι f' ω.2.2 n, ω.1, fun k m ↦ csaUpload α ι (ω.1 k) (ω.2.1 k) m)) = g ∘ σ := by
    funext ω; dsimp [g]; rw [hA ω, hQ ω]; rfl
  rw [hcomp, csaMeasure_def]; exact (map_uniformFintype_comp_equiv σ g).symm
omit [Fintype F] [MeasurableSpace F] [MeasurableSingletonClass F] in
/-- Bijective reparametrization of the CSA sample space expressing the collector's entire view
$(A_{[1:N]}^{\mathbf{f}}, Q_{[1:N]}^{\mathbf{f}}, Z')$ as a deterministic function of
$(W^{\mathbf{f}}, Z^*, Z')$ where $(Z^*, Z')$ is independent of $W$. -/
theorem exists_csa_collector_reparam {K N L E : ℕ} (hE : 1 ≤ E)
    (α : Fin N → F) (ι : Fin L → F) (hαι : ∀ n l, α n + ι l ≠ 0) (f : Fin K → F) (hf : f ≠ 0) :
    ∃ (ZStar : csaSampleSpace F K L E → (Fin K → Fin L → Fin E → F))
      (e : csaSampleSpace F K L E ≃
        (Fin K → Fin L → F) × ((Fin K → Fin L → Fin E → F) × (Fin L → Fin K → F)))
      (gObs : ((Fin K → Fin L → Fin E → F) × (Fin L → Fin K → F)) × (Fin L → F) →
        (Fin N → F) × (Fin N → Fin L → Fin K → F) × (Fin L → Fin K → F)),
      (∀ ω, e ω = (ω.1, (ZStar ω, ω.2.2))) ∧
      ∀ ω, (fun n ↦ csaAnswer α ι ω.1 ω.2.1 f ω.2.2 n, fun n ↦ csaQuery α ι f ω.2.2 n, ω.2.2) =
        gObs ((ZStar ω, ω.2.2), linearCombMsg f ω.1) := by
  classical
  have hk₀_ex : ∃ k₀ : Fin K, f k₀ ≠ 0 := Function.ne_iff.mp hf
  let k₀ : Fin K := Classical.choose hk₀_ex; have hfk₀ : f k₀ ≠ 0 := Classical.choose_spec hk₀_ex
  let uVec : (Fin K → F) → (Fin K → F) := fun z'_l ↦ Classical.choose (exists_csaMaskVec hfk₀ z'_l)
  have hu_z' : ∀ z'_l : Fin K → F, (∑ k : Fin K, uVec z'_l k * z'_l k) = 0 :=
    fun z'_l ↦ (Classical.choose_spec (exists_csaMaskVec hfk₀ z'_l)).1
  have hu_w : ∀ (w_l z'_l : Fin K → F), (∑ k : Fin K, w_l k * z'_l k) -
      (∑ j : Fin K, w_l j * csaProjZ' f k₀ z'_l j) * (∑ k : Fin K, uVec z'_l k * f k) =
        (z'_l k₀ / f k₀) * (∑ k : Fin K, f k * w_l k) :=
    fun w_l z'_l ↦ (Classical.choose_spec (exists_csaMaskVec hfk₀ z'_l)).2 w_l
  let e₀ : Fin E := ⟨0, hE⟩
  let shiftZ : (Fin K → Fin L → F) → (Fin L → Fin K → F) →
      (Fin K → Fin L → Fin E → F) → (Fin K → Fin L → Fin E → F) := fun w z' z k l e ↦
    if e = e₀ then z k l e - (∑ j : Fin K, w j l * csaProjZ' f k₀ (z' l) j) * uVec (z' l) k
    else z k l e
  let unshiftZ : (Fin K → Fin L → F) → (Fin L → Fin K → F) →
      (Fin K → Fin L → Fin E → F) → (Fin K → Fin L → Fin E → F) := fun w z' z k l e ↦
    if e = e₀ then z k l e + (∑ j : Fin K, w j l * csaProjZ' f k₀ (z' l) j) * uVec (z' l) k
    else z k l e
  let wBase : (Fin L → F) → (Fin K → Fin L → F) :=
    fun y k l ↦ if k = k₀ then (f k₀)⁻¹ * y l else 0
  have hlm : ∀ (v : Fin K → Fin L → F) (l : Fin L),
      linearCombMsg f v l = ∑ k : Fin K, f k * v k l := fun _ _ ↦ rfl
  have hAnswer_eq : ∀ (w : Fin K → Fin L → F) (z : Fin K → Fin L → Fin E → F)
      (z' : Fin L → Fin K → F) (n : Fin N), csaAnswer α ι w (shiftZ w z' z) f z' n =
        csaAnswer α ι (wBase (linearCombMsg f w)) z f z' n := by
    intro w z z' n; apply (div_left_inj₀ (csaDelta_ne_zero hαι n)).mp
    rw [csaAnswer_div_csaDelta hαι, csaAnswer_div_csaDelta hαι]
    have hlin : linearCombMsg f (wBase (linearCombMsg f w)) = linearCombMsg f w := by
      ext l; rw [hlm]; dsimp [wBase]
      simp_rw [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        mul_inv_cancel_left₀ hfk₀]
    rw [hlin]; congr 1; rw [← eval_csaInterferencePoly, ← eval_csaInterferencePoly]; congr 1
    dsimp [csaInterferencePoly]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp_rw [Finset.sum_add_distrib, Finset.sum_comm (s := Finset.univ (α := Fin K))]
    have hdeg1 : ∀ e : Fin E,
        (∑ k : Fin K, (Polynomial.C (ι l) + Polynomial.X) ^ (e.1 + 1) *
          Polynomial.C (shiftZ w z' z k l e * z' l k)) =
        (∑ k : Fin K, (Polynomial.C (ι l) + Polynomial.X) ^ (e.1 + 1) *
          Polynomial.C (z k l e * z' l k)) := fun e ↦ by
      simp_rw [← Finset.mul_sum, ← map_sum]; congr 2
      by_cases he : e = e₀
      · subst he
        have hstep : ∀ k : Fin K, shiftZ w z' z k l e₀ * z' l k =
            z k l e₀ * z' l k - (∑ j : Fin K, w j l * csaProjZ' f k₀ (z' l) j) *
              (uVec (z' l) k * z' l k) := fun k ↦ by dsimp [shiftZ]; ring
        simp_rw [hstep, Finset.sum_sub_distrib, ← Finset.mul_sum, hu_z' (z' l), mul_zero, sub_zero]
      · refine Finset.sum_congr rfl fun k _ ↦ ?_; dsimp [shiftZ]; simp only [he, ↓reduceIte]
    rw [Finset.sum_congr rfl fun e _ ↦ hdeg1 e]; congr 1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e₀), ← Finset.add_sum_erase _ (fun e : Fin E ↦
      ∑ k : Fin K, (Polynomial.C (ι l) + Polynomial.X) ^ e.1 *
        Polynomial.C (z k l e * f k)) (Finset.mem_univ e₀)]
    have hErase : (∑ e ∈ Finset.univ.erase e₀, ∑ k : Fin K,
        (Polynomial.C (ι l) + Polynomial.X) ^ e.1 * Polynomial.C (shiftZ w z' z k l e * f k)) =
      (∑ e ∈ Finset.univ.erase e₀, ∑ k : Fin K,
        (Polynomial.C (ι l) + Polynomial.X) ^ e.1 * Polynomial.C (z k l e * f k)) :=
      Finset.sum_congr rfl fun e he ↦ Finset.sum_congr rfl fun k _ ↦ by
        have hne : e ≠ e₀ := (Finset.mem_erase.mp he).1; dsimp [shiftZ]; simp only [hne, ↓reduceIte]
    rw [hErase, ← add_assoc, ← add_assoc]; congr 1
    have he0 : ∀ k : Fin K, (Polynomial.C (ι l) + Polynomial.X) ^ e₀.1 *
        Polynomial.C (shiftZ w z' z k l e₀ * f k) =
        Polynomial.C (z k l e₀ * f k - (∑ j : Fin K, w j l * csaProjZ' f k₀ (z' l) j) *
          (uVec (z' l) k * f k)) := fun k ↦ by
      dsimp [e₀, shiftZ]; rw [pow_zero, one_mul]; congr 1; ring
    have he0' : ∀ k : Fin K, (Polynomial.C (ι l) + Polynomial.X) ^ e₀.1 *
        Polynomial.C (z k l e₀ * f k) = Polynomial.C (z k l e₀ * f k) := fun k ↦ by
      dsimp [e₀]; rw [pow_zero, one_mul]
    simp_rw [he0, he0', ← map_sum, ← map_add]; congr 1
    have hwBase_sum : (∑ x : Fin K, wBase (linearCombMsg f w) x l * z' l x) =
        (z' l k₀ / f k₀) * (∑ k : Fin K, f k * w k l) := by
      dsimp [wBase]; rw [hlm]
      simp_rw [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]; ring
    rw [hwBase_sum]; simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [← hu_w (fun k ↦ w k l) (z' l)]; ring
  let ZStar : csaSampleSpace F K L E → (Fin K → Fin L → Fin E → F) :=
    fun ω ↦ unshiftZ ω.1 ω.2.2 ω.2.1
  let e : csaSampleSpace F K L E ≃
      (Fin K → Fin L → F) × ((Fin K → Fin L → Fin E → F) × (Fin L → Fin K → F)) :=
    { toFun := fun ω ↦ (ω.1, (ZStar ω, ω.2.2))
      invFun := fun p ↦ (p.1, shiftZ p.1 p.2.2 p.2.1, p.2.2)
      left_inv := fun ⟨w, z, z'⟩ ↦ by
        ext1 <;> [rfl; (ext1 <;> [
          (funext k l e; dsimp [shiftZ, unshiftZ, ZStar]; split_ifs <;> ring); rfl])]
      right_inv := fun ⟨w, z, z'⟩ ↦ by
        ext1 <;> [rfl; (ext1 <;> [
          (funext k l e; dsimp [shiftZ, unshiftZ, ZStar]; split_ifs <;> ring); rfl])] }
  let gObs : ((Fin K → Fin L → Fin E → F) × (Fin L → Fin K → F)) × (Fin L → F) →
      (Fin N → F) × (Fin N → Fin L → Fin K → F) × (Fin L → Fin K → F) :=
    fun p ↦ (fun n ↦ csaAnswer α ι (wBase p.2) p.1.1 f p.1.2 n,
      fun n ↦ csaQuery α ι f p.1.2 n, p.1.2)
  refine ⟨ZStar, e, gObs, fun _ ↦ rfl, fun ⟨w, z, z'⟩ ↦ ?_⟩
  dsimp [gObs]; congr 1; funext n
  have hshift : shiftZ w z' (ZStar (w, z, z')) = z := by
    funext k l e; dsimp [shiftZ, unshiftZ, ZStar]; split_ifs <;> ring
  change csaAnswer α ι w z f z' n =
    csaAnswer α ι (wBase (linearCombMsg f w)) (ZStar (w, z, z')) f z' n
  rw [← hAnswer_eq w (ZStar (w, z, z')) z' n, hshift]
/-- **User privacy against the data collector** (Eq. (13), Eqs. (52)–(56)). -/
theorem csa_user_privacy_collector {K N L E : ℕ} (hE : 1 ≤ E)
    (α : Fin N → F) (ι : Fin L → F) (hαι : ∀ n l, α n + ι l ≠ 0) (f : Fin K → F) (hf : f ≠ 0) :
    qaryCondMutualInfo F (fun (ω : csaSampleSpace F K L E) ↦ ω.1)
      (fun ω ↦ (fun n ↦ csaAnswer α ι ω.1 ω.2.1 f ω.2.2 n,
        fun n ↦ csaQuery α ι f ω.2.2 n, ω.2.2))
      (linearCombMsgRV f (fun ω ↦ ω.1)) (csaMeasure F K L E) = 0 := by
  obtain ⟨ZStar, e, gObs, he, hObs⟩ := exists_csa_collector_reparam hE α ι hαι f hf
  have hindep : qaryMutualInfo F (fun (ω : csaSampleSpace F K L E) ↦ ω.1)
      (fun ω ↦ (ZStar ω, ω.2.2)) (csaMeasure F K L E) = 0 := by
    let eUnit : csaSampleSpace F K L E ≃
        ((Fin K → Fin L → F) × ((Fin K → Fin L → Fin E → F) × (Fin L → Fin K → F))) × Unit :=
      { toFun := fun ω ↦ (e ω, ())
        invFun := fun p ↦ e.symm p.1
        left_inv := fun ω ↦ e.symm_apply_apply ω
        right_inv := fun ⟨p, ()⟩ ↦ Prod.ext (e.apply_symm_apply p) rfl }
    rw [csaMeasure_def]
    exact qaryMutualInfo_eq_zero_of_prod_equiv F eUnit fun ω ↦ by simp [eUnit, he ω]
  let W := fun (ω : csaSampleSpace F K L E) ↦ ω.1; let WF := linearCombMsgRV f W
  let V := fun (ω : csaSampleSpace F K L E) ↦ (ZStar ω, ω.2.2)
  let Obs := fun (ω : csaSampleSpace F K L E) ↦
    (fun n ↦ csaAnswer α ι ω.1 ω.2.1 f ω.2.2 n, fun n ↦ csaQuery α ι f ω.2.2 n, ω.2.2)
  have hW_V : qaryCondEntropy F W (fun ω ↦ (WF ω, V ω)) (csaMeasure F K L E) =
      qaryCondEntropy F W WF (csaMeasure F K L E) :=
    qaryCondEntropy_cond_eq_of_indep_det F hindep
      (qaryCondEntropy_comp_self F id W (csaMeasure F K L E))
      (qaryCondEntropy_comp_self F (linearCombMsg f) W (csaMeasure F K L E))
      (qaryCondEntropy_comp_self F id V (csaMeasure F K L E))
  have hswap : qaryCondEntropy F W (fun ω ↦ (V ω, WF ω)) (csaMeasure F K L E) =
      qaryCondEntropy F W (fun ω ↦ (WF ω, V ω)) (csaMeasure F K L E) :=
    qaryCondEntropy_comp_equiv_right F MeasurableEquiv.prodComm W
      (fun ω ↦ (WF ω, V ω)) (csaMeasure F K L E)
  have hMI_V : qaryCondMutualInfo F V W WF (csaMeasure F K L E) = 0 := by
    rw [qaryCondMutualInfo_comm, qaryCondMutualInfo_eq_cond_sub, hswap, hW_V, sub_self]
  have hObs_eq : Obs = gObs ∘ (fun ω ↦ (V ω, WF ω)) := funext hObs
  have hObs_det : qaryCondEntropy F Obs (fun ω ↦ (V ω, WF ω)) (csaMeasure F K L E) = 0 := by
    rw [hObs_eq]; exact qaryCondEntropy_comp_self F gObs (fun ω ↦ (V ω, WF ω)) (csaMeasure F K L E)
  rw [qaryCondMutualInfo_comm]
  linarith [qaryCondMutualInfo_le_of_det_left F (V := W) hObs_det,
    qaryCondMutualInfo_nonneg F Obs W WF (csaMeasure F K L E)]
private theorem qaryCondMutualInfo_eq_zero_of_indep_det (F' : Type*) [Fintype F']
    {Ω X Y W₀ Z₀ : Type*} [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Finite Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [Fintype W₀] [MeasurableSpace W₀] [MeasurableSingletonClass W₀]
    [Fintype Z₀] [MeasurableSpace Z₀] [MeasurableSingletonClass Z₀]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : Ω → X} {V : Ω → Y} {Obs : Ω → Z₀}
    (proj : X → W₀) (gObs : Y × W₀ → Z₀) (hindep : qaryMutualInfo F' W V P = 0)
    (hObs : ∀ ω, Obs ω = gObs (V ω, proj (W ω))) :
    qaryCondMutualInfo F' W Obs (fun ω ↦ proj (W ω)) P = 0 := by
  cases nonempty_fintype Y
  let WF : Ω → W₀ := fun ω ↦ proj (W ω)
  have hW_V : qaryCondEntropy F' W (fun ω ↦ (WF ω, V ω)) P = qaryCondEntropy F' W WF P :=
    qaryCondEntropy_cond_eq_of_indep_det F' hindep
      (qaryCondEntropy_comp_self F' id W P)
      (qaryCondEntropy_comp_self F' proj W P)
      (qaryCondEntropy_comp_self F' id V P)
  have hswap : qaryCondEntropy F' W (fun ω ↦ (V ω, WF ω)) P =
      qaryCondEntropy F' W (fun ω ↦ (WF ω, V ω)) P :=
    qaryCondEntropy_comp_equiv_right F' MeasurableEquiv.prodComm W (fun ω ↦ (WF ω, V ω)) P
  have hMI_V : qaryCondMutualInfo F' V W WF P = 0 := by
    rw [qaryCondMutualInfo_comm, qaryCondMutualInfo_eq_cond_sub, hswap, hW_V, sub_self]
  have hObs_eq : Obs = gObs ∘ (fun ω ↦ (V ω, WF ω)) := funext hObs
  have hObs_det : qaryCondEntropy F' Obs (fun ω ↦ (V ω, WF ω)) P = 0 := by
    rw [hObs_eq]
    exact qaryCondEntropy_comp_self F' gObs (fun ω ↦ (V ω, WF ω)) P
  rw [qaryCondMutualInfo_comm]
  linarith [qaryCondMutualInfo_le_of_det_left F' (V := W) hObs_det,
    qaryCondMutualInfo_nonneg F' Obs W WF P]
theorem csa_msg_uniform {K L E : ℕ} :
    shannonEntropyRVReal (fun (ω : csaSampleSpace F K L E) ↦ ω.1) (csaMeasure F K L E) =
      Real.log (Fintype.card (Fin K → Fin L → F)) := by
  rw [csaMeasure_def]
  exact shannonEntropyRVReal_of_prod_equiv (Equiv.refl (csaSampleSpace F K L E)) fun _ ↦ rfl
theorem csa_upload_det {K N L E : ℕ} (α : Fin N → F) (ι : Fin L → F) (k : Fin K) :
    qaryCondEntropy F
      (fun (ω : csaSampleSpace F K L E) (n : Fin N) ↦ csaUpload α ι (ω.1 k) (ω.2.1 k) n)
      (fun ω ↦ (ω.1 k, ω.2.1 k)) (csaMeasure F K L E) = 0 := by
  let g : (Fin L → F) × (Fin L → Fin E → F) → (Fin N → Fin L → F) :=
    fun p n ↦ csaUpload α ι p.1 p.2 n
  have hcomp : (fun (ω : csaSampleSpace F K L E) (n : Fin N) ↦
      csaUpload α ι (ω.1 k) (ω.2.1 k) n) = g ∘ (fun ω ↦ (ω.1 k, ω.2.1 k)) := rfl
  rw [hcomp, qaryCondEntropy_comp_self]
theorem csa_query_det {K N L E : ℕ} (α : Fin N → F) (ι : Fin L → F) (f : Fin K → F) (n : Fin N) :
    qaryCondEntropy F (fun (ω : csaSampleSpace F K L E) ↦ csaQuery α ι f ω.2.2 n)
      (fun ω ↦ ω.2.2) (csaMeasure F K L E) = 0 := by
  let g : (Fin L → Fin K → F) → (Fin L → Fin K → F) := fun z' ↦ csaQuery α ι f z' n
  have hcomp : (fun (ω : csaSampleSpace F K L E) ↦ csaQuery α ι f ω.2.2 n) =
      g ∘ (fun ω ↦ ω.2.2) := rfl
  rw [hcomp, qaryCondEntropy_comp_self]
theorem csa_msg_noise_query_indep {K N L E : ℕ} (α : Fin N → F) (ι : Fin L → F) (f : Fin K → F) :
    qaryMutualInfo F (fun (ω : csaSampleSpace F K L E) ↦ (ω.1, ω.2.1))
      (fun ω ↦ (fun n ↦ csaQuery α ι f ω.2.2 n, ω.2.2)) (csaMeasure F K L E) = 0 := by
  let U := fun (ω : csaSampleSpace F K L E) ↦ (ω.1, ω.2.1)
  let Z' := fun (ω : csaSampleSpace F K L E) ↦ ω.2.2
  let QAll := fun (ω : csaSampleSpace F K L E) (n : Fin N) ↦ csaQuery α ι f ω.2.2 n
  let e : csaSampleSpace F K L E ≃ (((Fin K → Fin L → F) × (Fin K → Fin L → Fin E → F)) ×
      (Fin L → Fin K → F)) × PUnit.{1} :=
    (Equiv.prodAssoc _ _ _).symm.trans (Equiv.prodPUnit _).symm
  have hUZ' : qaryMutualInfo F U Z' (csaMeasure F K L E) = 0 := by
    rw [csaMeasure_def]; exact qaryMutualInfo_eq_zero_of_prod_equiv F e fun _ ↦ rfl
  let gQ : (Fin L → Fin K → F) → (Fin N → Fin L → Fin K → F) := fun z' n ↦ csaQuery α ι f z' n
  have hcomp : QAll = gQ ∘ Z' := rfl
  have hQ_det : qaryCondEntropy F QAll Z' (csaMeasure F K L E) = 0 := by
    rw [hcomp, qaryCondEntropy_comp_self]
  linarith [qaryCondEntropy_add_det_right F (U := U) hQ_det,
    qaryMutualInfo_eq_sub_qaryCondEntropy F U (fun ω ↦ (QAll ω, Z' ω)) (csaMeasure F K L E),
    qaryMutualInfo_eq_sub_qaryCondEntropy F U Z' (csaMeasure F K L E)]
theorem csa_answer_det {K N L E : ℕ} (α : Fin N → F) (ι : Fin L → F) (f : Fin K → F) (n : Fin N) :
    qaryCondEntropy F (fun (ω : csaSampleSpace F K L E) ↦ csaAnswer α ι ω.1 ω.2.1 f ω.2.2 n)
      (fun ω ↦ (csaQuery α ι f ω.2.2 n, fun k ↦ csaUpload α ι (ω.1 k) (ω.2.1 k) n))
      (csaMeasure F K L E) = 0 := by
  let g : (Fin L → Fin K → F) × (Fin K → Fin L → F) → F :=
    fun qd ↦ ∑ l : Fin L, ∑ k : Fin K, qd.2 k l * qd.1 l k
  let V := fun (ω : csaSampleSpace F K L E) ↦
    (csaQuery α ι f ω.2.2 n, fun k ↦ csaUpload α ι (ω.1 k) (ω.2.1 k) n)
  have hcomp : (fun (ω : csaSampleSpace F K L E) ↦ csaAnswer α ι ω.1 ω.2.1 f ω.2.2 n) =
      g ∘ V := rfl
  rw [hcomp, qaryCondEntropy_comp_self]
theorem csa_decodability {K L E : ℕ} {α : Fin (L + (E + 1)) → F} {ι : Fin L → F}
    (hαι : ∀ n l, α n + ι l ≠ 0) (hα : Function.Injective α) (hι : Function.Injective ι)
    (f : Fin K → F) :
    qaryCondEntropy F (linearCombMsgRV f (fun (ω : csaSampleSpace F K L E) ↦ ω.1))
      (fun ω ↦ (fun n ↦ csaAnswer α ι ω.1 ω.2.1 f ω.2.2 n,
        fun n ↦ csaQuery α ι f ω.2.2 n, ω.2.2)) (csaMeasure F K L E) ≤ 0 := by
  let V := fun (ω : csaSampleSpace F K L E) ↦
    (fun n ↦ csaAnswer α ι ω.1 ω.2.1 f ω.2.2 n, fun n ↦ csaQuery α ι f ω.2.2 n, ω.2.2)
  let g : (Fin (L + (E + 1)) → F) ×
      (Fin (L + (E + 1)) → Fin L → Fin K → F) × (Fin L → Fin K → F) → (Fin L → F) :=
    fun v ↦ csaReconstruct α ι v.1
  have hcomp : linearCombMsgRV f (fun (ω : csaSampleSpace F K L E) ↦ ω.1) = g ∘ V := by
    funext ω; exact (csaReconstruct_csaAnswer hαι hα hι ω.1 ω.2.1 f ω.2.2).symm
  rw [hcomp, qaryCondEntropy_comp_self]

private theorem csa_msg_noise_query_indep_zero {K N L E : ℕ} :
    qaryMutualInfo F (fun (ω : csaSampleSpace F K L E) ↦ (ω.1, ω.2.1))
      (fun ω ↦ (fun (_ : Fin N) ↦ (0 : Fin L → Fin K → F), ω.2.2))
      (csaMeasure F K L E) = 0 := by
  let U := fun (ω : csaSampleSpace F K L E) ↦ (ω.1, ω.2.1)
  let Z' := fun (ω : csaSampleSpace F K L E) ↦ ω.2.2
  let e : csaSampleSpace F K L E ≃ (((Fin K → Fin L → F) × (Fin K → Fin L → Fin E → F)) ×
      (Fin L → Fin K → F)) × PUnit.{1} :=
    (Equiv.prodAssoc _ _ _).symm.trans (Equiv.prodPUnit _).symm
  have hUZ' : qaryMutualInfo F U Z' (csaMeasure F K L E) = 0 := by
    rw [csaMeasure_def]; exact qaryMutualInfo_eq_zero_of_prod_equiv F e fun _ ↦ rfl
  let gQ : (Fin L → Fin K → F) → (Fin N → Fin L → Fin K → F) := fun _ _ ↦ 0
  have hQ_det : qaryCondEntropy F (fun ω ↦ gQ (Z' ω)) Z' (csaMeasure F K L E) = 0 :=
    qaryCondEntropy_comp_self F gQ Z' (csaMeasure F K L E)
  linarith [qaryCondEntropy_add_det_right F (U := U) hQ_det,
    qaryMutualInfo_eq_sub_qaryCondEntropy F U (fun ω ↦ (gQ (Z' ω), Z' ω)) (csaMeasure F K L E),
    qaryMutualInfo_eq_sub_qaryCondEntropy F U Z' (csaMeasure F K L E)]

private theorem csa_user_privacy_collector_zero {K N L E : ℕ} :
    qaryCondMutualInfo F (fun (ω : csaSampleSpace F K L E) ↦ ω.1)
      (fun ω ↦ (fun (_ : Fin N) ↦ (0 : F), fun (_ : Fin N) ↦ (0 : Fin L → Fin K → F), ω.2.2))
      (linearCombMsgRV (0 : Fin K → F) (fun ω ↦ ω.1)) (csaMeasure F K L E) = 0 := by
  have hindep : qaryMutualInfo F (fun (ω : csaSampleSpace F K L E) ↦ ω.1)
      (fun ω ↦ ω.2.2) (csaMeasure F K L E) = 0 := by
    let e : csaSampleSpace F K L E ≃
        ((Fin K → Fin L → F) × (Fin L → Fin K → F)) × (Fin K → Fin L → Fin E → F) :=
      { toFun := fun ω ↦ ((ω.1, ω.2.2), ω.2.1)
        invFun := fun p ↦ (p.1.1, p.2, p.1.2)
        left_inv := fun ⟨_, _, _⟩ ↦ rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
    rw [csaMeasure_def]
    exact qaryMutualInfo_eq_zero_of_prod_equiv F e fun _ ↦ rfl
  let gObs : (Fin L → Fin K → F) × (Fin L → F) →
      (Fin N → F) × (Fin N → Fin L → Fin K → F) × (Fin L → Fin K → F) :=
    fun p ↦ (fun _ ↦ 0, fun _ ↦ 0, p.1)
  exact qaryCondMutualInfo_eq_zero_of_indep_det F (linearCombMsg (0 : Fin K → F)) gObs hindep
    fun _ ↦ rfl

end CSAScheme

section CSASchemeDef
variable (F : Type*) [Field F] [Fintype F] [MeasurableSpace F] [MeasurableSingletonClass F]
/-- **The Section V Cross Subspace Alignment (CSA) scheme** packaged as a complete
`EpidemiologicalScheme` for $N = L + (E + 1)$ servers. For $\mathbf{f} = 0$, the collector sends
zero queries and receives zero answers so user privacy holds unconditionally for all
$\mathbf{f}$. -/
def csaScheme {K L E : ℕ} (hE : 1 ≤ E) (α : Fin (L + (E + 1)) → F) (ι : Fin L → F)
    (hαι : ∀ n l, α n + ι l ≠ 0) (hα : Function.Injective α) :
    EpidemiologicalScheme F (csaSampleSpace F K L E) (csaMeasure F K L E) K (L + (E + 1)) E L
      (Fin L → Fin E → F) (Fin L → F) (Fin L → Fin K → F) (Fin L → Fin K → F) F where
  W := fun ω ↦ ω.1
  Z := fun ω ↦ ω.2.1
  D := fun k n ω ↦ csaUpload α ι (ω.1 k) (ω.2.1 k) n
  Z' := fun ω ↦ ω.2.2
  Q := fun f n ω ↦ @ite _ (f = 0) (Classical.propDecidable _) 0 (csaQuery α ι f ω.2.2 n)
  answerFn := fun _ q d ↦ ∑ l : Fin L, ∑ k : Fin K, d k l * q l k
  A := fun f n ω ↦
    @ite _ (f = 0) (Classical.propDecidable _) 0 (csaAnswer α ι ω.1 ω.2.1 f ω.2.2 n)
  answer_eq := fun f n ω ↦ by
    classical
    by_cases hf : f = 0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hf), ite_eq_left_of_eq_true _ _ (eq_true hf)]
      simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hf), ite_eq_right_of_eq_false _ _ (eq_false hf)]
      rfl
  reconstruct := fun ans _ _ _ ↦ csaReconstruct α ι ans
  msg_uniform := csa_msg_uniform
  user_privacy_servers := fun S hS ↦ csa_user_privacy_servers (by omega) hαι hα S hS
  upload_det := csa_upload_det α ι
  query_det := fun f n ↦ by
    classical
    by_cases hf : f = 0
    · have hQ : (fun ω : csaSampleSpace F K L E ↦
          @ite _ (f = 0) (Classical.propDecidable _) (0 : Fin L → Fin K → F)
            (csaQuery α ι f ω.2.2 n)) =
          (fun _ : Fin L → Fin K → F ↦ (0 : Fin L → Fin K → F)) ∘ (fun ω ↦ ω.2.2) := by
        funext ω; exact ite_eq_left_of_eq_true _ _ (eq_true hf)
      rw [hQ, qaryCondEntropy_comp_self]
    · have hQ : (fun ω : csaSampleSpace F K L E ↦
          @ite _ (f = 0) (Classical.propDecidable _) (0 : Fin L → Fin K → F)
            (csaQuery α ι f ω.2.2 n)) =
          (fun ω ↦ csaQuery α ι f ω.2.2 n) := by
        funext ω; exact ite_eq_right_of_eq_false _ _ (eq_false hf)
      rw [hQ]; exact csa_query_det α ι f n
  msg_noise_query_indep := fun f ↦ by
    classical
    by_cases hf : f = 0
    · have hQ : (fun (ω : csaSampleSpace F K L E) ↦
          (fun n ↦ @ite _ (f = 0) (Classical.propDecidable _) (0 : Fin L → Fin K → F)
              (csaQuery α ι f ω.2.2 n),
           ω.2.2)) =
          (fun ω ↦ (fun _ ↦ (0 : Fin L → Fin K → F), ω.2.2)) := by
        funext ω; refine Prod.ext (funext fun _ ↦ ite_eq_left_of_eq_true _ _ (eq_true hf)) rfl
      rw [hQ]; exact csa_msg_noise_query_indep_zero
    · have hQ : (fun (ω : csaSampleSpace F K L E) ↦
          (fun n ↦ @ite _ (f = 0) (Classical.propDecidable _) (0 : Fin L → Fin K → F)
              (csaQuery α ι f ω.2.2 n),
           ω.2.2)) =
          (fun ω ↦ (fun n ↦ csaQuery α ι f ω.2.2 n, ω.2.2)) := by
        funext ω; refine Prod.ext (funext fun _ ↦ ite_eq_right_of_eq_false _ _ (eq_false hf)) rfl
      rw [hQ]; exact csa_msg_noise_query_indep α ι f
  user_privacy_collector := fun f ↦ by
    classical
    by_cases hf : f = 0
    · subst hf
      have hObs : (fun (ω : csaSampleSpace F K L E) ↦
          (fun n ↦ @ite _ ((0 : Fin K → F) = 0) (Classical.propDecidable _) (0 : F)
              (csaAnswer α ι ω.1 ω.2.1 0 ω.2.2 n),
           fun n ↦ @ite _ ((0 : Fin K → F) = 0) (Classical.propDecidable _) (0 : Fin L → Fin K → F)
              (csaQuery α ι 0 ω.2.2 n),
           ω.2.2)) =
          (fun ω ↦ (fun _ ↦ 0, fun _ ↦ 0, ω.2.2)) := by
        funext ω
        refine Prod.ext (funext fun _ ↦ ite_eq_left_of_eq_true _ _ (eq_true rfl))
          (Prod.ext (funext fun _ ↦ ite_eq_left_of_eq_true _ _ (eq_true rfl)) rfl)
      rw [hObs]; exact csa_user_privacy_collector_zero
    · have hObs : (fun (ω : csaSampleSpace F K L E) ↦
          (fun n ↦ @ite _ (f = 0) (Classical.propDecidable _) (0 : F)
              (csaAnswer α ι ω.1 ω.2.1 f ω.2.2 n),
           fun n ↦ @ite _ (f = 0) (Classical.propDecidable _) (0 : Fin L → Fin K → F)
              (csaQuery α ι f ω.2.2 n),
           ω.2.2)) =
          (fun ω ↦ (fun n ↦ csaAnswer α ι ω.1 ω.2.1 f ω.2.2 n,
           fun n ↦ csaQuery α ι f ω.2.2 n, ω.2.2)) := by
        funext ω
        refine Prod.ext (funext fun _ ↦ ite_eq_right_of_eq_false _ _ (eq_false hf))
          (Prod.ext (funext fun _ ↦ ite_eq_right_of_eq_false _ _ (eq_false hf)) rfl)
      rw [hObs]; exact csa_user_privacy_collector hE α ι hαι f hf
  collector_privacy_server := fun n f f' hff' ↦ by
    have hf : f ≠ 0 := hff'.ne_zero 0
    have hf' : f' ≠ 0 := hff'.ne_zero 1
    have hL : (fun (ω : csaSampleSpace F K L E) ↦
        (@ite _ (f = 0) (Classical.propDecidable _) (0 : F) (csaAnswer α ι ω.1 ω.2.1 f ω.2.2 n),
         @ite _ (f = 0) (Classical.propDecidable _) (0 : Fin L → Fin K → F)
           (csaQuery α ι f ω.2.2 n),
         ω.1)) =
        (fun ω ↦ (csaAnswer α ι ω.1 ω.2.1 f ω.2.2 n, csaQuery α ι f ω.2.2 n, ω.1)) := by
      funext ω
      refine Prod.ext (ite_eq_right_of_eq_false _ _ (eq_false hf))
        (Prod.ext (ite_eq_right_of_eq_false _ _ (eq_false hf)) rfl)
    have hR : (fun (ω : csaSampleSpace F K L E) ↦
        (@ite _ (f' = 0) (Classical.propDecidable _) (0 : F) (csaAnswer α ι ω.1 ω.2.1 f' ω.2.2 n),
         @ite _ (f' = 0) (Classical.propDecidable _) (0 : Fin L → Fin K → F)
           (csaQuery α ι f' ω.2.2 n),
         ω.1)) =
        (fun ω ↦ (csaAnswer α ι ω.1 ω.2.1 f' ω.2.2 n, csaQuery α ι f' ω.2.2 n, ω.1)) := by
      funext ω
      refine Prod.ext (ite_eq_right_of_eq_false _ _ (eq_false hf'))
        (Prod.ext (ite_eq_right_of_eq_false _ _ (eq_false hf')) rfl)
    rw [hL, hR]
    let proj : F × (Fin L → Fin K → F) × (Fin K → Fin L → F) ×
        (Fin K → Fin (L + (E + 1)) → Fin L → F) →
        F × (Fin L → Fin K → F) × (Fin K → Fin L → F) :=
      fun p ↦ (p.1, p.2.1, p.2.2.1)
    have h1 : ∀ g : Fin K → F,
        (csaMeasure F K L E).map (fun ω ↦ (csaAnswer α ι ω.1 ω.2.1 g ω.2.2 n,
          csaQuery α ι g ω.2.2 n, ω.1)) =
        ((csaMeasure F K L E).map (fun ω ↦ (csaAnswer α ι ω.1 ω.2.1 g ω.2.2 n,
          csaQuery α ι g ω.2.2 n, ω.1,
          fun k m ↦ csaUpload α ι (ω.1 k) (ω.2.1 k) m))).map proj := fun g ↦
      (Measure.map_map (g := proj)
        (f := fun ω : csaSampleSpace F K L E ↦ (csaAnswer α ι ω.1 ω.2.1 g ω.2.2 n,
          csaQuery α ι g ω.2.2 n, ω.1,
          fun k m ↦ csaUpload α ι (ω.1 k) (ω.2.1 k) m))
        Measurable.of_discrete Measurable.of_discrete).symm
    rw [h1 f, h1 f', csa_collector_privacy_server hαι n f f']
variable {F}
/-- The CSA scheme reconstructs $W^{\mathbf{f}}$ with point-for-point equality on every $\omega$. -/
@[simp]
theorem csaScheme_reconstructedMsg_eq {K L E : ℕ} (hE : 1 ≤ E)
    {α : Fin (L + (E + 1)) → F} {ι : Fin L → F} (hαι : ∀ n l, α n + ι l ≠ 0)
    (hα : Function.Injective α) (hι : Function.Injective ι) (f : Fin K → F) :
    (csaScheme F hE α ι hαι hα).reconstructedMsg f =
      linearCombMsgRV f (csaScheme F hE α ι hαι hα).W := by
  funext ω
  classical
  by_cases hf : f = 0
  · subst hf
    rw [EpidemiologicalScheme.reconstructedMsg_def, linearCombMsgRV_apply]
    change csaReconstruct α ι (fun n ↦ @ite _ ((0 : Fin K → F) = 0) (Classical.propDecidable _)
        (0 : F) (csaAnswer α ι ω.1 ω.2.1 0 ω.2.2 n)) =
      linearCombMsg 0 ω.1
    ext l
    rw [csaReconstruct_apply, linearCombMsg_apply]
    have hzero : (fun i : Fin (L + (E + 1)) ↦
        @ite _ ((0 : Fin K → F) = 0) (Classical.propDecidable _) (0 : F)
          (csaAnswer α ι ω.1 ω.2.1 0 ω.2.2 i) / csaDelta α ι i) = 0 := by
      funext i
      rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), zero_div, Pi.zero_apply]
    rw [hzero, Matrix.mulVec_zero, Pi.zero_apply]
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero]
  · rw [EpidemiologicalScheme.reconstructedMsg_def, linearCombMsgRV_apply]
    change csaReconstruct α ι (fun n ↦ @ite _ (f = 0) (Classical.propDecidable _) (0 : F)
        (csaAnswer α ι ω.1 ω.2.1 f ω.2.2 n)) =
      linearCombMsg f ω.1
    have hA : (fun n ↦ @ite _ (f = 0) (Classical.propDecidable _) (0 : F)
        (csaAnswer α ι ω.1 ω.2.1 f ω.2.2 n)) = csaAnswer α ι ω.1 ω.2.1 f ω.2.2 := by
      funext n; exact ite_eq_right_of_eq_false _ _ (eq_false hf)
    rw [hA]
    exact csaReconstruct_csaAnswer hαι hα hι ω.1 ω.2.1 f ω.2.2
/-- The CSA scheme has decoding error probability $P_e(\mathbf{f}) = 0$ for every $\mathbf{f}$. -/
@[simp]
theorem csaScheme_decodingErrorProb_eq_zero {K L E : ℕ} (hE : 1 ≤ E)
    {α : Fin (L + (E + 1)) → F} {ι : Fin L → F} (hαι : ∀ n l, α n + ι l ≠ 0)
    (hα : Function.Injective α) (hι : Function.Injective ι) (f : Fin K → F) :
    (csaScheme F hE α ι hαι hα).decodingErrorProb f = 0 := by
  change (csaMeasure F K L E).real
    {ω | (csaScheme F hE α ι hαι hα).reconstructedMsg f ω ≠
      linearCombMsgRV f (csaScheme F hE α ι hαι hα).W ω} = 0
  rw [csaScheme_reconstructedMsg_eq hE hαι hα hι]; simp
/-- The CSA scheme has worst-case decoding error probability $P_e = 0$. -/
@[simp]
theorem csaScheme_maxDecodingErrorProb_eq_zero {K L E : ℕ} (hE : 1 ≤ E)
    {α : Fin (L + (E + 1)) → F} {ι : Fin L → F} (hαι : ∀ n l, α n + ι l ≠ 0)
    (hα : Function.Injective α) (hι : Function.Injective ι) :
    (csaScheme F (K := K) hE α ι hαι hα).maxDecodingErrorProb = 0 :=
  (EpidemiologicalScheme.maxDecodingErrorProb_eq_zero_iff _).mpr
    (csaScheme_decodingErrorProb_eq_zero hE hαι hα hι)
/-- The CSA scheme has zero Fano conditional-entropy slack. -/
@[simp]
theorem csaScheme_fanoSlack_eq_zero {K L E : ℕ} (hE : 1 ≤ E)
    {α : Fin (L + (E + 1)) → F} {ι : Fin L → F} (hαι : ∀ n l, α n + ι l ≠ 0)
    (hα : Function.Injective α) (hι : Function.Injective ι) :
    (csaScheme F (K := K) hE α ι hαι hα).fanoSlack = 0 :=
  EpidemiologicalScheme.fanoSlack_eq_zero_of_maxDecodingErrorProb_eq_zero _
    (csaScheme_maxDecodingErrorProb_eq_zero hE hαι hα hι)
/-- Each server answer $A_n^{\mathbf{f}} \in F$ satisfies $H_q(A_n^{\mathbf{f}}) \le 1$. -/
theorem qaryEntropy_csaScheme_answer_le_one {K L E : ℕ} (hE : 1 ≤ E)
    {α : Fin (L + (E + 1)) → F} {ι : Fin L → F} (hαι : ∀ n l, α n + ι l ≠ 0)
    (hα : Function.Injective α) (f : Fin K → F)
    (n : Fin (L + (E + 1))) :
    qaryEntropy F ((csaScheme F hE α ι hαι hα).A f n) (csaMeasure F K L E) ≤ 1 := by
  change shannonEntropyRVReal ((csaScheme F hE α ι hαι hα).A f n) (csaMeasure F K L E) /
    Real.log (Fintype.card F) ≤ 1
  rw [div_le_iff₀ (log_card_pos F), one_mul]; exact shannonEntropyReal_le_log_card _
/-- Total server download entropy satisfies $\sum_{n=1}^N H_q(A_n^{\mathbf{f}}) \le N$. -/
theorem sum_qaryEntropy_csaScheme_answer_le {K L E : ℕ} (hE : 1 ≤ E)
    {α : Fin (L + (E + 1)) → F} {ι : Fin L → F} (hαι : ∀ n l, α n + ι l ≠ 0)
    (hα : Function.Injective α) (f : Fin K → F) :
    (∑ n : Fin (L + (E + 1)),
        qaryEntropy F ((csaScheme F hE α ι hαι hα).A f n) (csaMeasure F K L E)) ≤
      ((L + (E + 1) : ℕ) : ℝ) := by
  refine (Finset.sum_le_sum fun n _ ↦
    qaryEntropy_csaScheme_answer_le_one hE hαι hα f n).trans_eq (by simp)
/-- For any $\mathbf{f} \ne 0$, $L = H_q(W^{\mathbf{f}}) \le \sum_{n=1}^N H_q(A_n^{\mathbf{f}})$. -/
theorem le_sum_qaryEntropy_csaScheme_answer {K L E : ℕ} (hE : 1 ≤ E)
    {α : Fin (L + (E + 1)) → F} {ι : Fin L → F} (hαι : ∀ n l, α n + ι l ≠ 0)
    (hα : Function.Injective α) (hι : Function.Injective ι) {f : Fin K → F} (hf : f ≠ 0) :
    (L : ℝ) ≤ ∑ n : Fin (L + (E + 1)),
      qaryEntropy F ((csaScheme F hE α ι hαι hα).A f n) (csaMeasure F K L E) := by
  let S := csaScheme F (K := K) hE α ι hαι hα; let P := csaMeasure F K L E
  let C : csaSampleSpace F K L E → PUnit.{1} := fun _ ↦ PUnit.unit
  have hCond_eq : ∀ {X : Type _} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
      (U : csaSampleSpace F K L E → X), qaryCondEntropy F U C P = qaryEntropy F U P := by
    intro X _ _ _ U
    change condEntropyRVReal U C P / Real.log (Fintype.card F) =
      shannonEntropyRVReal U P / Real.log (Fintype.card F)
    rw [condEntropyRVReal_const_right PUnit.unit Measurable.of_discrete.aemeasurable]
  have hcomp : linearCombMsgRV f S.W = (csaReconstruct α ι) ∘ (fun ω n ↦ S.A f n ω) := by
    funext ω; exact (csaScheme_reconstructedMsg_eq hE hαι hα hι f |> fun h ↦ congrFun h ω).symm
  have hle1 : qaryEntropy F (linearCombMsgRV f S.W) P ≤ qaryEntropy F (fun ω n ↦ S.A f n ω) P := by
    rw [← hCond_eq (linearCombMsgRV f S.W), ← hCond_eq (fun ω n ↦ S.A f n ω), hcomp]
    exact qaryCondEntropy_comp_left_le F (csaReconstruct α ι) (fun ω n ↦ S.A f n ω) C P
  have hle2 : qaryEntropy F (fun ω n ↦ S.A f n ω) P ≤
      ∑ n : Fin (L + (E + 1)), qaryEntropy F (S.A f n) P := by
    rw [← hCond_eq (fun ω n ↦ S.A f n ω), ← qaryCondEntropy_subTuple_univ]
    refine (qaryCondEntropy_subTuple_le_sum F (S.A f) C P Finset.univ).trans_eq ?_
    exact Finset.sum_congr rfl fun n _ ↦ hCond_eq (S.A f n)
  linarith [qaryEntropy_linearCombMsgRV hf S.msg_uniform]
/-- **Achievable communication rate of the CSA scheme** (Eq. (57), Section V, lines 580–585):
for $L \ge 1$ and $\mathbf{f} \ne 0$, $\frac{L}{L + (E + 1)} \le R(\mathbf{f}) \le 1$. -/
theorem le_csaScheme_commRate {K L E : ℕ} (hL : 1 ≤ L) (hE : 1 ≤ E)
    {α : Fin (L + (E + 1)) → F} {ι : Fin L → F} (hαι : ∀ n l, α n + ι l ≠ 0)
    (hα : Function.Injective α) (hι : Function.Injective ι) {f : Fin K → F} (hf : f ≠ 0) :
    (L : ℝ) / ((L + (E + 1) : ℕ) : ℝ) ≤ (csaScheme F hE α ι hαι hα).commRate f ∧
    (csaScheme F hE α ι hαι hα).commRate f ≤ 1 := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hlow := le_sum_qaryEntropy_csaScheme_answer hE hαι hα hι hf
  have hhigh := sum_qaryEntropy_csaScheme_answer_le hE hαι hα f
  have hsum_pos : 0 < ∑ n : Fin (L + (E + 1)),
      qaryEntropy F ((csaScheme F hE α ι hαι hα).A f n) (csaMeasure F K L E) :=
    lt_of_lt_of_le hL_pos hlow
  exact ⟨div_le_div_of_nonneg_left hL_pos.le hsum_pos hhigh, (div_le_one hsum_pos).mpr hlow⟩
end CSASchemeDef

section CSAZeroScheme
variable (F : Type*) [Field F] [Fintype F] [MeasurableSpace F] [MeasurableSingletonClass F]

/-- Sample space for the $E = 0$ CSA scheme with $K \ge 1$ users: user messages $W$,
a shared server random scalar $S_0 \in F$ uploaded by user $0$, and collector randomness $Z'$. -/
abbrev csaZeroSampleSpace (K L : ℕ) : Type _ :=
  (Fin K → Fin L → F) × F × (Fin L → Fin K → F)

/-- Uniform probability measure on `csaZeroSampleSpace F K L`. -/
irreducible_def csaZeroMeasure (K L : ℕ) : Measure (csaZeroSampleSpace F K L) :=
  (PMF.uniformFintype (csaZeroSampleSpace F K L)).toMeasure

instance instIsProbabilityMeasureCsaZeroMeasure (K L : ℕ) :
    IsProbabilityMeasure (csaZeroMeasure F K L) := by
  rw [csaZeroMeasure_def]
  exact PMF.toMeasure.isProbabilityMeasure _

variable {F}

omit [Fintype F] [MeasurableSpace F] [MeasurableSingletonClass F] in
/-- Server answer in the $E = 0$ CSA scheme:
$A_n^{\mathbf{f}} = \Delta_n S_0 + \sum_{l,k} W_k^l Q_{n,l,k}^{\mathbf{f}}$. -/
def csaZeroAnswer {K N L : ℕ} (α : Fin N → F) (ι : Fin L → F)
    (w : Fin K → Fin L → F) (s₀ : F) (f : Fin K → F) (z' : Fin L → Fin K → F)
    (n : Fin N) : F :=
  csaDelta α ι n * s₀ + csaAnswer α ι w (fun _ _ (_ : Fin 0) ↦ (0 : F)) f z' n

omit [Fintype F] [MeasurableSpace F] [MeasurableSingletonClass F] in
theorem csaZeroAnswer_def {K N L : ℕ} (α : Fin N → F) (ι : Fin L → F)
    (w : Fin K → Fin L → F) (s₀ : F) (f : Fin K → F) (z' : Fin L → Fin K → F)
    (n : Fin N) :
    csaZeroAnswer α ι w s₀ f z' n =
      csaDelta α ι n * s₀ + csaAnswer α ι w (fun _ _ (_ : Fin 0) ↦ (0 : F)) f z' n := by rfl

omit [Fintype F] [MeasurableSpace F] [MeasurableSingletonClass F] in
/-- Cauchy–Vandermonde answer identity for the $E = 0$ CSA scheme ($N = L + 1$). -/
theorem csaZeroAnswer_div_csaDelta_eq_mulVec_cauchyVandermonde {K L : ℕ}
    {α : Fin (L + (0 + 1)) → F} {ι : Fin L → F} (hαι : ∀ n l, α n + ι l ≠ 0)
    (w : Fin K → Fin L → F) (s₀ : F) (f : Fin K → F) (z' : Fin L → Fin K → F) :
    (fun i : Fin (L + (0 + 1)) ↦ csaZeroAnswer α ι w s₀ f z' i / csaDelta α ι i) =
      (Matrix.cauchyVandermonde α ι).mulVec
        (Fin.addCases (linearCombMsg f w)
          (fun _ : Fin (0 + 1) ↦ s₀ + ∑ l : Fin L, ∑ k : Fin K, w k l * z' l k)) := by
  ext i
  have hΔ : csaDelta α ι i ≠ 0 := csaDelta_ne_zero hαι i
  dsimp [csaZeroAnswer]
  rw [add_div, mul_div_cancel_left₀ _ hΔ, csaAnswer_div_csaDelta hαι]
  conv_rhs => rw [Matrix.mulVec, dotProduct, Fin.sum_univ_add]
  simp [csaInterferenceCoeff, csaInterferencePoly]
  ring

omit [Fintype F] [MeasurableSpace F] [MeasurableSingletonClass F] in
/-- Zero-error reconstruction for the $E = 0$ CSA scheme. -/
theorem csaReconstruct_csaZeroAnswer {K L : ℕ} {α : Fin (L + (0 + 1)) → F} {ι : Fin L → F}
    (hαι : ∀ n l, α n + ι l ≠ 0) (hα : Function.Injective α) (hι : Function.Injective ι)
    (w : Fin K → Fin L → F) (s₀ : F) (f : Fin K → F) (z' : Fin L → Fin K → F) :
    csaReconstruct α ι (csaZeroAnswer α ι w s₀ f z') = linearCombMsg f w := by
  ext l
  dsimp [csaReconstruct]
  rw [csaZeroAnswer_div_csaDelta_eq_mulVec_cauchyVandermonde hαι, Matrix.mulVec_mulVec]
  have hunit : IsUnit (Matrix.cauchyVandermonde α ι).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_cauchyVandermonde hαι hα hι)
  rw [Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec, Fin.addCases_left]

section
variable (F)

/-- **The $E = 0$ Cross Subspace Alignment scheme** for $K \ge 1$ users and $N = L + 1$ servers,
where user $0$ supplies a shared server random scalar $S_0 \in F$ to mask the degree-$0$
interference from the data collector. -/
def csaZeroScheme {K L : ℕ} (hK : 1 ≤ K) (α : Fin (L + (0 + 1)) → F) (ι : Fin L → F)
    (hαι : ∀ n l, α n + ι l ≠ 0) :
    EpidemiologicalScheme F (csaZeroSampleSpace F K L) (csaZeroMeasure F K L)
      K (L + (0 + 1)) 0 L F ((Fin L → F) × F) (Fin L → Fin K → F) (Fin L → Fin K → F) F where
  W := fun ω ↦ ω.1
  Z := fun ω k ↦ if k = ⟨0, hK⟩ then ω.2.1 else 0
  D := fun k _ ω ↦ (ω.1 k, if k = ⟨0, hK⟩ then ω.2.1 else 0)
  Z' := fun ω ↦ ω.2.2
  Q := fun f n ω ↦ csaQuery α ι f ω.2.2 n
  answerFn := fun n q d ↦
    csaDelta α ι n * (d ⟨0, hK⟩).2 + ∑ l : Fin L, ∑ k : Fin K, (d k).1 l * q l k
  A := fun f n ω ↦ csaZeroAnswer α ι ω.1 ω.2.1 f ω.2.2 n
  answer_eq := fun _ _ _ ↦ by
    dsimp [csaZeroAnswer, csaAnswer, csaServerStorage, csaUpload]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  reconstruct := fun ans _ _ _ ↦ csaReconstruct α ι ans
  msg_uniform := by
    rw [csaZeroMeasure_def]
    exact shannonEntropyRVReal_of_prod_equiv (Equiv.refl _) fun _ ↦ rfl
  user_privacy_servers := fun S hS ↦ by
    have hSe : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hS)
    subst hSe
    have : Subsingleton (Fin K × ↥(∅ : Finset (Fin (L + (0 + 1)))) → (Fin L → F) × F) :=
      ⟨fun a b ↦ funext fun p ↦ False.elim (Finset.notMem_empty _ p.2.2)⟩
    have h0 : qaryEntropy F
        (fun (ω : csaZeroSampleSpace F K L) (p : Fin K × ↥(∅ : Finset (Fin (L + (0 + 1))))) ↦
          (ω.1 p.1, if p.1 = ⟨0, hK⟩ then ω.2.1 else 0)) (csaZeroMeasure F K L) = 0 := by
      rw [qaryEntropy_def, shannonEntropyRVReal_def]
      have hle := shannonEntropyReal_le_log_card
        ((csaZeroMeasure F K L).map (fun (ω : csaZeroSampleSpace F K L)
          (p : Fin K × ↥(∅ : Finset (Fin (L + (0 + 1))))) ↦
            (ω.1 p.1, if p.1 = ⟨0, hK⟩ then ω.2.1 else 0)))
      rw [Fintype.card_unique, Nat.cast_one, Real.log_one] at hle
      have hnn := shannonEntropyReal_nonneg
        ((csaZeroMeasure F K L).map (fun (ω : csaZeroSampleSpace F K L)
          (p : Fin K × ↥(∅ : Finset (Fin (L + (0 + 1))))) ↦
            (ω.1 p.1, if p.1 = ⟨0, hK⟩ then ω.2.1 else 0)))
      rw [show shannonEntropyReal _ = 0 from le_antisymm hle hnn, zero_div]
    linarith [qaryMutualInfo_nonneg F
        (fun (ω : csaZeroSampleSpace F K L) (p : Fin K × ↥(∅ : Finset (Fin (L + (0 + 1))))) ↦
          (ω.1 p.1, if p.1 = ⟨0, hK⟩ then ω.2.1 else 0))
        (fun ω ↦ ω.1) (csaZeroMeasure F K L),
      qaryMutualInfo_eq_sub_qaryCondEntropy F
        (fun (ω : csaZeroSampleSpace F K L) (p : Fin K × ↥(∅ : Finset (Fin (L + (0 + 1))))) ↦
          (ω.1 p.1, if p.1 = ⟨0, hK⟩ then ω.2.1 else 0))
        (fun ω ↦ ω.1) (csaZeroMeasure F K L),
      qaryCondEntropy_nonneg F
        (fun (ω : csaZeroSampleSpace F K L) (p : Fin K × ↥(∅ : Finset (Fin (L + (0 + 1))))) ↦
          (ω.1 p.1, if p.1 = ⟨0, hK⟩ then ω.2.1 else 0))
        (fun ω ↦ ω.1) (csaZeroMeasure F K L)]
  upload_det := fun k ↦ by
    let g : (Fin L → F) × F → Fin (L + (0 + 1)) → (Fin L → F) × F := fun p _ ↦ p
    have hcomp : (fun (ω : csaZeroSampleSpace F K L) (_ : Fin (L + (0 + 1))) ↦
        (ω.1 k, if k = ⟨0, hK⟩ then ω.2.1 else 0)) =
        g ∘ (fun ω ↦ (ω.1 k, if k = ⟨0, hK⟩ then ω.2.1 else 0)) := rfl
    rw [hcomp, qaryCondEntropy_comp_self]
  query_det := fun f n ↦ by
    let g : (Fin L → Fin K → F) → Fin L → Fin K → F := fun z' ↦ csaQuery α ι f z' n
    have hcomp : (fun (ω : csaZeroSampleSpace F K L) ↦ csaQuery α ι f ω.2.2 n) =
        g ∘ (fun ω ↦ ω.2.2) := rfl
    rw [hcomp, qaryCondEntropy_comp_self]
  msg_noise_query_indep := fun f ↦ by
    let U : csaZeroSampleSpace F K L → (Fin K → Fin L → F) × (Fin K → F) :=
      fun ω ↦ (ω.1, fun k ↦ if k = ⟨0, hK⟩ then ω.2.1 else 0)
    let Z' := fun (ω : csaZeroSampleSpace F K L) ↦ ω.2.2
    let QAll := fun (ω : csaZeroSampleSpace F K L) n ↦ csaQuery α ι f ω.2.2 n
    let gU : (Fin K → Fin L → F) × F →
        (Fin K → Fin L → F) × (Fin K → F) := fun p ↦ (p.1, fun k ↦ if k = ⟨0, hK⟩ then p.2 else 0)
    let e : csaZeroSampleSpace F K L ≃ ((Fin K → Fin L → F) × F) × (Fin L → Fin K → F) :=
      { toFun := fun ω ↦ ((ω.1, ω.2.1), ω.2.2)
        invFun := fun p ↦ (p.1.1, p.1.2, p.2)
        left_inv := fun ⟨_, _, _⟩ ↦ rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
    have hInd0 : qaryMutualInfo F (fun (ω : csaZeroSampleSpace F K L) ↦ (ω.1, ω.2.1)) Z'
        (csaZeroMeasure F K L) = 0 := by
      rw [csaZeroMeasure_def]
      exact qaryMutualInfo_eq_zero_of_prod_equiv F
        (e.trans (Equiv.prodPUnit.{1} _).symm) fun _ ↦ rfl
    have hU_eq : U = gU ∘ (fun ω ↦ (ω.1, ω.2.1)) := rfl
    have hUZ' : qaryMutualInfo F U Z' (csaZeroMeasure F K L) = 0 := by
      have h1 := qaryCondEntropy_le_comp_right F Z' (fun ω ↦ (ω.1, ω.2.1)) gU
        (csaZeroMeasure F K L)
      rw [← hU_eq] at h1
      linarith [qaryCondEntropy_le_qaryEntropy F Z' U (csaZeroMeasure F K L),
        qaryMutualInfo_eq_sub_qaryCondEntropy F Z' (fun ω ↦ (ω.1, ω.2.1)) (csaZeroMeasure F K L),
        qaryMutualInfo_eq_sub_qaryCondEntropy F (fun ω ↦ (ω.1, ω.2.1)) Z' (csaZeroMeasure F K L),
        qaryEntropy_prod_eq_left F (fun ω ↦ (ω.1, ω.2.1)) Z' (csaZeroMeasure F K L),
        qaryEntropy_prod_eq_right F (fun ω ↦ (ω.1, ω.2.1)) Z' (csaZeroMeasure F K L),
        qaryMutualInfo_eq_sub_qaryCondEntropy F Z' U (csaZeroMeasure F K L),
        qaryMutualInfo_eq_sub_qaryCondEntropy F U Z' (csaZeroMeasure F K L),
        qaryEntropy_prod_eq_left F U Z' (csaZeroMeasure F K L),
        qaryEntropy_prod_eq_right F U Z' (csaZeroMeasure F K L),
        qaryMutualInfo_nonneg F U Z' (csaZeroMeasure F K L)]
    let gQ : (Fin L → Fin K → F) → (Fin (L + (0 + 1)) → Fin L → Fin K → F) :=
      fun z' n ↦ csaQuery α ι f z' n
    have hQ_det : qaryCondEntropy F QAll Z' (csaZeroMeasure F K L) = 0 :=
      qaryCondEntropy_comp_self F gQ Z' (csaZeroMeasure F K L)
    linarith [qaryCondEntropy_add_det_right F (U := U) hQ_det,
      qaryMutualInfo_eq_sub_qaryCondEntropy F U (fun ω ↦ (QAll ω, Z' ω)) (csaZeroMeasure F K L),
      qaryMutualInfo_eq_sub_qaryCondEntropy F U Z' (csaZeroMeasure F K L)]
  user_privacy_collector := fun f ↦ by
    let SStar : csaZeroSampleSpace F K L → F := fun ω ↦
      ω.2.1 + ∑ l : Fin L, ∑ k : Fin K, ω.1 k l * ω.2.2 l k
    let e : csaZeroSampleSpace F K L ≃ (Fin K → Fin L → F) × (F × (Fin L → Fin K → F)) :=
      { toFun := fun ω ↦ (ω.1, (SStar ω, ω.2.2))
        invFun := fun p ↦ (p.1, p.2.1 - ∑ l : Fin L, ∑ k : Fin K, p.1 k l * p.2.2 l k, p.2.2)
        left_inv := fun ⟨w, s, z'⟩ ↦ by dsimp [SStar]; ext1 <;> [rfl; (ext1 <;> [ring; rfl])]
        right_inv := fun ⟨w, s, z'⟩ ↦ by dsimp [SStar]; ext1 <;> [rfl; (ext1 <;> [ring; rfl])] }
    have hindep : qaryMutualInfo F (fun (ω : csaZeroSampleSpace F K L) ↦ ω.1)
        (fun ω ↦ (SStar ω, ω.2.2)) (csaZeroMeasure F K L) = 0 := by
      rw [csaZeroMeasure_def]
      exact qaryMutualInfo_eq_zero_of_prod_equiv F
        (e.trans (Equiv.prodPUnit.{1} _).symm) fun _ ↦ rfl
    let gObs : (F × (Fin L → Fin K → F)) × (Fin L → F) →
        (Fin (L + (0 + 1)) → F) × (Fin (L + (0 + 1)) → Fin L → Fin K → F) ×
          (Fin L → Fin K → F) := fun p ↦
      (fun n ↦ csaDelta α ι n *
          ((Matrix.cauchyVandermonde α ι).mulVec (Fin.addCases p.2 (fun _ ↦ p.1.1)) n),
        fun n ↦ csaQuery α ι f p.1.2 n, p.1.2)
    refine qaryCondMutualInfo_eq_zero_of_indep_det F (linearCombMsg f) gObs hindep fun ω ↦ ?_
    dsimp [gObs]
    refine Prod.ext (funext fun n ↦ ?_) rfl
    have hdiv := congrFun
      (csaZeroAnswer_div_csaDelta_eq_mulVec_cauchyVandermonde hαι ω.1 ω.2.1 f ω.2.2) n
    have hΔ : csaDelta α ι n ≠ 0 := csaDelta_ne_zero hαι n
    exact (div_left_inj₀ hΔ).mp (by
      rw [hdiv, mul_div_cancel_left₀ _ hΔ])
  collector_privacy_server := fun n f f' _ ↦ by
    let σ : csaZeroSampleSpace F K L ≃ csaZeroSampleSpace F K L :=
      { toFun := fun ω ↦ (ω.1, ω.2.1, fun l k ↦ ω.2.2 l k + (ι l + α n)⁻¹ * (f' k - f k))
        invFun := fun ω ↦ (ω.1, ω.2.1, fun l k ↦ ω.2.2 l k + (ι l + α n)⁻¹ * (f k - f' k))
        left_inv := fun ⟨_, _, _⟩ ↦ by ext1 <;> [rfl; (ext1 <;> [rfl; (ext l k; ring)])]
        right_inv := fun ⟨_, _, _⟩ ↦ by ext1 <;> [rfl; (ext1 <;> [rfl; (ext l k; ring)])] }
    have hQ : ∀ ω : csaZeroSampleSpace F K L,
        csaQuery α ι f (σ ω).2.2 n = csaQuery α ι f' ω.2.2 n := fun ω ↦ by
      ext l k; dsimp [csaQuery, σ]; have ha : ι l + α n ≠ 0 := by rw [add_comm]; exact hαι n l
      field_simp; ring
    have hA : ∀ ω : csaZeroSampleSpace F K L,
        csaZeroAnswer α ι (σ ω).1 (σ ω).2.1 f (σ ω).2.2 n =
          csaZeroAnswer α ι ω.1 ω.2.1 f' ω.2.2 n := fun ω ↦ by
      dsimp [csaZeroAnswer, csaAnswer]; simp_rw [hQ ω]; rfl
    let g := fun (ω : csaZeroSampleSpace F K L) ↦
      (csaZeroAnswer α ι ω.1 ω.2.1 f ω.2.2 n, csaQuery α ι f ω.2.2 n, ω.1)
    have hcomp : (fun (ω : csaZeroSampleSpace F K L) ↦
        (csaZeroAnswer α ι ω.1 ω.2.1 f' ω.2.2 n, csaQuery α ι f' ω.2.2 n, ω.1)) = g ∘ σ := by
      funext ω; dsimp [g]; rw [hA ω, hQ ω]; rfl
    rw [hcomp, csaZeroMeasure_def]
    exact (map_uniformFintype_comp_equiv σ g).symm

end
end CSAZeroScheme
end Papers.arxiv_2212_05914
