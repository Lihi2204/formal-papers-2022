module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: W. T. Gowers, Thomas Karam,
   "Equidistribution of high-rank polynomials with variables restricted to subsets of
   $\mathbb{F}_p$", arXiv:2209.04932, https://arxiv.org/abs/2209.04932. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_04932.MultiAlphabet
public import Papers.arxiv_2209_04932.MultilinearSizeTwo
public import Papers.arxiv_2209_04932.PolyParts

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.ZMod.Basic
import Papers.arxiv_2209_04932.QuadraticForm

/-!
# Equidistribution of High-Rank Polynomials on Restricted Alphabets (§5 & §1)

Proves the main restricted-alphabet polynomial equidistribution theorem (`main.tex`, Theorem 1.4
`\label{Main theorem}`, lines 152 and 846–933) and deduces the classical Green–Tao equidistribution
theorem over $\mathbb{F}_p$ (`main.tex`, Theorem 1.1 `\label{Theorem of Green and Tao}`, line 91),
under standard Lean axioms together with the Janzer–Milićević and Karam (2026) published
`TensorRank` pillars.

## Main declarations

- `powerDiffAlphabet`, `powerDiffAlphabet_nonspan`: multi-alphabet linear independence of
  $(x')^j - (x'')^j$ ($1 \le j \le k \le |S| - 1$) on $\Sigma = S \times S$.
- `tupleTensor`, `norm_biasSet_lt_of_essentialPartitionRank_ge`: decoupled partition expansion and
  Case 2 bias upper bound (`main.tex`, lines 898–932).
- `allProfiles`, `polyBoundVars`, `polyBoundDeg`, `polyEquidistBound`: quantitative rank threshold
  $H_{p, d, S}(\varepsilon)$.
- `main_theorem`, `main_theorem_not_const`, `main_theorem_witness`: Theorem 1.4
  (`\label{Main theorem}`, `main.tex`, line 152) and concrete non-vacuity witness.
- `eq_of_agreesOn_univ_of_totalDegree_lt`, `greenTaoBound`, `green_tao_equidistribution`,
  `green_tao_poly_sum_mul`: Theorem 1.1 (`\label{Theorem of Green and Tao}`, `main.tex`, lines 91
  and 99).

## Source correspondence

Source file: `main.tex` (`arXiv:2209.04932`):
- Theorem `\label{Theorem of Green and Tao}` (line 91) and bilinear-product refinement (line 99):
  `greenTaoBound`, `green_tao_equidistribution`, `green_tao_poly_sum_mul`.
- Theorem `\label{Main theorem}` (line 152, proved in Section 5 lines 846–933):
  `polyEquidistBound`, `main_theorem`, `main_theorem_not_const`.

## Formalization notes

1. In `main.tex` line 152, $\mathrm{rk}_{d, S}\,P \le \mathrm{rk}_S\,P$ fails by $1$ when $d \ge 2$
   and $P$ agrees on $S^n$ with a nonzero constant
   (`Errata.errata_const_polyRankOn_lt_polyRankDegOn`);
   `polyEquidistBound` bounds both `polyRankOn S P` and `polyRankDegOn d S P` unconditionally, while
   `main_theorem_not_const` records `polyRankDegOn d S P ≤ polyRankOn S P` when $P$ is not a nonzero
   constant on $S^n$.
2. In `main.tex` line 866, an arbitrary $\mathrm{erk}\,P_s \le \kappa$ decomposition can use factors
   with $> D$ variables that cancel in the sum; branching directly on
   $\mathrm{epr}(\text{profileTensor } s\ P) \le \kappa$ via
   `exists_diag_and_factors_of_essentialPartitionRank_le` produces factors with at most $D - 1$
   variables directly.
3. In `main.tex` lines 922–923, $m_s(\mathbb{F}^{X_{\sigma(1)}} \times \dots)$ permutes the tensor
   slots unless $\sigma \in \mathrm{Stab}(s)$; indexing `tupleTensor X P ι` directly by ordered
   exponent tuples $\iota \in [k]^D$ repairs the identity while preserving partition rank at
   $\iota_0$.
4. In `main.tex` line 932, $(x')^i - (x'')^i$ on $S^2$ are linearly independent up to
   $k = \min(d - 1, |S| - 1)$ rather than $d - 1$ when $|S| \le d - 1$; initial exponent reduction
   (`exists_agreesOn_degree_and_vars_le`) ensures all exponents in $D$-variable parts ($D \ge 2$)
   lie in $\{1, \dots, k\}$.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2209_04932

/-! ### Power-difference multi-alphabet independence on $S \times S$ -/

section PowerDiffAlphabet

/-- Coordinate maps $\pi_j(x', x'') = (x')^{j+1} - (x'')^{j+1}$ ($0 \le j < k$) on $S \times S$
(`main.tex`, line 932). -/
def powerDiffAlphabet {p : ℕ} (S : Finset (ZMod p)) (k : ℕ) (j : Fin k) (u : ↥S × ↥S) : ZMod p :=
  u.1.1 ^ (j.1 + 1) - u.2.1 ^ (j.1 + 1)

lemma powerDiffAlphabet_apply {p : ℕ} (S : Finset (ZMod p)) (k : ℕ) (j : Fin k) (u : ↥S × ↥S) :
    powerDiffAlphabet S k j u = u.1.1 ^ (j.1 + 1) - u.2.1 ^ (j.1 + 1) := by rfl

private lemma poly_eval_sum {R ι : Type*} [CommSemiring R] (A : Finset ι)
    (g : ι → Polynomial R) (x : R) :
    Polynomial.eval x (∑ i ∈ A, g i) = ∑ i ∈ A, Polynomial.eval x (g i) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | insert a A ha ih => rw [Finset.sum_insert ha, Polynomial.eval_add, ih, Finset.sum_insert ha]

private lemma poly_coeff_sum {R ι : Type*} [Semiring R] (A : Finset ι)
    (g : ι → Polynomial R) (m : ℕ) :
    (∑ i ∈ A, g i).coeff m = ∑ i ∈ A, (g i).coeff m := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | insert a A ha ih => rw [Finset.sum_insert ha, Polynomial.coeff_add, ih, Finset.sum_insert ha]

/-- When $1 \le k \le |S| - 1$, the maps `powerDiffAlphabet S k j` on $S \times S$ are linearly
independent and do not span any nonzero constant (`main.tex`, line 932, repaired to
$k \le |S| - 1$). -/
theorem powerDiffAlphabet_nonspan {p k : ℕ} [Fact p.Prime] {S : Finset (ZMod p)}
    (hk : 1 ≤ k) (hSk : k + 1 ≤ S.card) (β : Fin k → ZMod p) (w : ZMod p)
    (h : ∀ u : ↥S × ↥S, ∑ j : Fin k, β j * powerDiffAlphabet S k j u = w) :
    (∀ j : Fin k, β j = 0) ∧ w = 0 := by
  classical
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨s₀, hs₀⟩ := hSne
  let u₀ : ↥S := ⟨s₀, hs₀⟩
  have hw0 : w = 0 := by
    have hdiag := h (u₀, u₀)
    simpa [powerDiffAlphabet_apply] using hdiag.symm
  refine ⟨fun j ↦ ?_, hw0⟩
  let c₀ : ZMod p := - ∑ r : Fin k, β r * s₀ ^ (r.1 + 1)
  let R : Polynomial (ZMod p) :=
    Polynomial.C c₀ + ∑ r : Fin k, Polynomial.C (β r) * Polynomial.X ^ (r.1 + 1)
  have hR_deg : R.natDegree ≤ k := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
    exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun r _ ↦
      (Polynomial.natDegree_C_mul_X_pow_le (β r) (r.1 + 1)).trans (by have := r.isLt; omega)
  have hR_eval : ∀ s ∈ S, Polynomial.eval s R = 0 := fun s hs ↦ by
    have hu := h (⟨s, hs⟩, u₀)
    rw [hw0] at hu
    dsimp only [R, c₀]
    rw [Polynomial.eval_add, Polynomial.eval_C, poly_eval_sum]
    have hsum : (∑ r : Fin k, Polynomial.eval s (Polynomial.C (β r) * Polynomial.X ^ (r.1 + 1))) =
        ∑ r : Fin k, β r * s ^ (r.1 + 1) :=
      Finset.sum_congr rfl fun r _ ↦ by simp
    rw [hsum]
    have hexp : ∑ r : Fin k, β r * (s ^ (r.1 + 1) - s₀ ^ (r.1 + 1)) =
        (∑ r : Fin k, β r * s ^ (r.1 + 1)) - ∑ r : Fin k, β r * s₀ ^ (r.1 + 1) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun r _ ↦ mul_sub (β r) _ _
    simp only [powerDiffAlphabet_apply] at hu
    rw [hexp] at hu
    linear_combination hu
  have hR_zero : R = 0 := by
    by_contra hR_ne
    have hsub : S ⊆ R.roots.toFinset := fun s hs ↦ by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hR_ne]
      exact hR_eval s hs
    have hcard := (Finset.card_le_card hsub).trans
      ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' R).trans hR_deg))
    omega
  have hcoeff : R.coeff (j.1 + 1) = β j := by
    dsimp only [R]
    rw [Polynomial.coeff_add, Polynomial.coeff_C, ite_eq_right (Nat.succ_ne_zero j.1),
      zero_add, poly_coeff_sum, Finset.sum_eq_single j]
    · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_left rfl, mul_one]
    · intro r _ hrj
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        ite_eq_right (fun heq ↦ hrj (Fin.ext (Nat.succ.inj heq.symm))), mul_zero]
    · exact fun hnot ↦ (hnot (Finset.mem_univ j)).elim
  have := hk
  rw [← hcoeff, hR_zero, Polynomial.coeff_zero]

end PowerDiffAlphabet

/-! ### Decoupled partition expansion and Case 2 contradiction -/

section DecoupledCaseTwo

private lemma finsupp_sum_apply_mt {ι α : Type*} (A : Finset ι) (g : ι → α →₀ ℕ) (v : α) :
    (∑ i ∈ A, g i) v = ∑ i ∈ A, g i v := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | insert i A hi ih => rw [Finset.sum_insert hi, Finsupp.add_apply, ih, Finset.sum_insert hi]

/-- Tensor of monomial coefficients of `P` supported on `∏_{r=0}^{D-1} X_r` with exponent sequence
`r ↦ (ι r).1 + 1`. -/
noncomputable def tupleTensor {F : Type*} [CommSemiring F] {n D k : ℕ}
    (X : Fin D → Finset (Fin n)) (P : MvPolynomial (Fin n) F)
    (ι : Fin D → Fin k) : (Fin D → Fin n) → F :=
  fun idx ↦ if ∀ r : Fin D, idx r ∈ X r then
    P.coeff (∑ r : Fin D, Finsupp.single (idx r) ((ι r).1 + 1))
  else 0

lemma tupleTensor_apply {F : Type*} [CommSemiring F] {n D k : ℕ} (X : Fin D → Finset (Fin n))
    (P : MvPolynomial (Fin n) F) (ι : Fin D → Fin k) (idx : Fin D → Fin n) :
    tupleTensor X P ι idx = if ∀ r : Fin D, idx r ∈ X r then
      P.coeff (∑ r : Fin D, Finsupp.single (idx r) ((ι r).1 + 1))
    else 0 := by rfl

private lemma exp_bound_of_disjoint_monomial {n D d M : ℕ} (hD : 2 ≤ D)
    {idx : Fin D → Fin n} (hinj : Function.Injective idx) {u : Fin n →₀ ℕ}
    (hu_eq : u = ∑ r : Fin D, Finsupp.single (idx r) (u (idx r)))
    (hu1 : ∀ r : Fin D, 1 ≤ u (idx r)) (hdeg : (u.sum fun _ e ↦ e) ≤ d)
    (hexp : ∀ i : Fin n, u i ≤ M) (r : Fin D) :
    u (idx r) ≤ min (d - 1) M := by
  refine le_min ?_ (hexp (idx r))
  have hsum_eq : ∑ j : Fin D, u (idx j) = u.sum fun _ e ↦ e := by
    have haux : ∀ A : Finset (Fin D),
        ((∑ j ∈ A, Finsupp.single (idx j) (u (idx j))).sum fun _ e ↦ e) =
          ∑ j ∈ A, u (idx j) := by
      intro A
      induction A using Finset.induction_on with
      | empty => simp
      | insert j A hj ih =>
        rw [Finset.sum_insert hj, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
          Finsupp.sum_single_index rfl, ih, Finset.sum_insert hj]
    calc ∑ j : Fin D, u (idx j)
        = (∑ j : Fin D, Finsupp.single (idx j) (u (idx j))).sum fun _ e ↦ e :=
          (haux Finset.univ).symm
      _ = u.sum fun _ e ↦ e := by rw [← hu_eq]
  let r' : Fin D := if r.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hrr' : r' ≠ r := by
    dsimp only [r']; split_ifs with hr0
    · exact fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
    · exact fun h ↦ hr0 (congrArg Fin.val h).symm
  have hpair : u (idx r) + u (idx r') ≤ ∑ j : Fin D, u (idx j) := by
    rw [← Finset.sum_pair (f := fun j ↦ u (idx j)) hrr'.symm]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ Nat.zero_le _
  have := hu1 r'
  have := hinj
  omega

private lemma sum_signCount_polyRestrictPartition_eq_sum_tupleTensor {F : Type*} [CommRing F]
    {n D d M : ℕ} (hD : 2 ≤ D) {X : Fin D → Finset (Fin n)}
    (hX : ∀ i j, i ≠ j → Disjoint (X i) (X j)) {P : MvPolynomial (Fin n) F}
    (hdeg : P.totalDegree ≤ d) (hvars : HasAtMostVars D P)
    (hexp : ∀ u ∈ P.support, ∀ i, u i ≤ M) (y₀ y₁ : Fin n → F) :
    let k := min (d - 1) M
    (∑ ν : Fin D → Bool, (-1 : F) ^ signCount ν *
        MvPolynomial.eval
          (fun v ↦ if h : ∃ i, v ∈ X i then (if ν h.choose then y₁ v else y₀ v) else y₀ v)
          (polyRestrictPartition X P)) =
      ∑ ι : Fin D → Fin k,
        TensorRank.toMultilinearMap (tupleTensor X P ι)
          (fun r i ↦ (y₀ i) ^ ((ι r).1 + 1) - (y₁ i) ^ ((ι r).1 + 1)) := by
  classical
  intro k
  let P_X := polyRestrictPartition X P
  let Φ : (Fin D → Fin k) × (Fin D → Fin n) → (Fin n →₀ ℕ) :=
    fun p ↦ ∑ r : Fin D, Finsupp.single (p.2 r) ((p.1 r).1 + 1)
  let Dom : Finset ((Fin D → Fin k) × (Fin D → Fin n)) :=
    Finset.univ.filter (fun p ↦ ∀ r : Fin D, p.2 r ∈ X r)
  have hΦ_inj : ∀ p₁ ∈ Dom, ∀ p₂ ∈ Dom, Φ p₁ = Φ p₂ → p₁ = p₂ := by
    rintro ⟨ι₁, idx₁⟩ hp₁ ⟨ι₂, idx₂⟩ hp₂ heq
    have h1 : ∀ r : Fin D, idx₁ r ∈ X r := (Finset.mem_filter.mp hp₁).2
    have h2 : ∀ r : Fin D, idx₂ r ∈ X r := (Finset.mem_filter.mp hp₂).2
    have hinj₁ : Function.Injective idx₁ := fun a b hab ↦ by
      by_contra hne; exact Finset.disjoint_left.mp (hX a b hne) (h1 a) (hab ▸ h1 b)
    have hinj₂ : Function.Injective idx₂ := fun a b hab ↦ by
      by_contra hne; exact Finset.disjoint_left.mp (hX a b hne) (h2 a) (hab ▸ h2 b)
    have hval₁ (r : Fin D) : Φ (ι₁, idx₁) (idx₁ r) = (ι₁ r).1 + 1 := by
      dsimp only [Φ]; rw [finsupp_sum_apply_mt, Finset.sum_eq_single r]
      · simp
      · intro j _ hjr; exact Finsupp.single_eq_of_ne (fun h ↦ hjr (hinj₁ h.symm))
      · exact fun h ↦ (h (Finset.mem_univ r)).elim
    have hval₂ (r : Fin D) : Φ (ι₂, idx₂) (idx₂ r) = (ι₂ r).1 + 1 := by
      dsimp only [Φ]; rw [finsupp_sum_apply_mt, Finset.sum_eq_single r]
      · simp
      · intro j _ hjr; exact Finsupp.single_eq_of_ne (fun h ↦ hjr (hinj₂ h.symm))
      · exact fun h ↦ (h (Finset.mem_univ r)).elim
    have hidx_eq : idx₁ = idx₂ := funext fun r ↦ by
      have hpos : Φ (ι₂, idx₂) (idx₁ r) ≠ 0 := by rw [← heq, hval₁ r]; omega
      dsimp only [Φ] at hpos; rw [finsupp_sum_apply_mt] at hpos
      obtain ⟨r', _, hr'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos
      have hv_eq : idx₂ r' = idx₁ r := by
        by_contra hne; exact hr' (Finsupp.single_eq_of_ne (Ne.symm hne))
      have hrr' : r' = r := by
        by_contra hne; exact Finset.disjoint_left.mp (hX r' r hne) (h2 r') (hv_eq ▸ h1 r)
      exact (hrr' ▸ hv_eq).symm
    subst hidx_eq
    refine Prod.ext (funext fun r ↦ Fin.ext ?_) rfl
    have hv := congrArg (· (idx₁ r)) heq
    rw [hval₁ r, hval₂ r] at hv
    dsimp only
    exact Nat.succ.inj hv
  conv_lhs =>
    arg 2; ext ν
    rw [(polyRestrictPartition X P).as_sum, map_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hrhs : (∑ ι : Fin D → Fin k,
        TensorRank.toMultilinearMap (tupleTensor X P ι)
          (fun r i ↦ (y₀ i) ^ ((ι r).1 + 1) - (y₁ i) ^ ((ι r).1 + 1))) =
      ∑ p ∈ Dom, P.coeff (Φ p) *
        ∏ r : Fin D, ((y₀ (p.2 r)) ^ ((p.1 r).1 + 1) - (y₁ (p.2 r)) ^ ((p.1 r).1 + 1)) := by
    simp_rw [TensorRank.toMultilinearMap_apply, tupleTensor_apply]
    rw [← Fintype.sum_prod_type', Finset.sum_filter]
    refine Finset.sum_congr rfl fun ⟨ι, idx⟩ _ ↦ ?_
    by_cases hmem : ∀ r : Fin D, idx r ∈ X r <;> simp [Φ, hmem]
  rw [hrhs]
  have hsub_img : (polyRestrictPartition X P).support ⊆ Dom.image Φ := fun u hu ↦ by
    have huP : u ∈ P.support := by
      rw [MvPolynomial.mem_support_iff] at hu ⊢
      intro hc0; apply hu; simp [coeff_polyRestrictPartition, hc0]
    have hsX : ∀ i : Fin D, ∃ v ∈ X i, 1 ≤ u v := by
      by_contra hnot
      exact (MvPolynomial.mem_support_iff.mp hu) (by simp [coeff_polyRestrictPartition, hnot])
    obtain ⟨idx, hidxX, hu1, hu_eq⟩ :=
      exists_mem_parts_of_card_support_le hX (hasAtMostVars_iff.mp hvars u huP) hsX
    have hinj : Function.Injective idx := fun a b hab ↦ by
      by_contra hne; exact Finset.disjoint_left.mp (hX a b hne) (hidxX a) (hab ▸ hidxX b)
    have hle_k : ∀ r : Fin D, u (idx r) ≤ k := fun r ↦
      exp_bound_of_disjoint_monomial hD hinj hu_eq hu1
        ((MvPolynomial.le_totalDegree huP).trans hdeg) (hexp u huP) r
    let ι : Fin D → Fin k := fun r ↦ ⟨u (idx r) - 1, by have := hu1 r; have := hle_k r; omega⟩
    refine Finset.mem_image.mpr ⟨(ι, idx), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hidxX⟩, ?_⟩
    dsimp only [Φ, ι]
    conv_rhs => rw [hu_eq]
    exact Finset.sum_congr rfl fun r _ ↦ by
      congr 1; have := hu1 r; omega
  rw [Finset.sum_subset hsub_img (fun u _ hu_not ↦ by
    rw [MvPolynomial.notMem_support_iff.mp hu_not]; simp)]
  rw [Finset.sum_image hΦ_inj]
  refine Finset.sum_congr rfl fun ⟨ι, idx⟩ hp ↦ ?_
  have hidxX : ∀ r : Fin D, idx r ∈ X r := (Finset.mem_filter.mp hp).2
  have hinj : Function.Injective idx := fun a b hab ↦ by
    by_contra hne; exact Finset.disjoint_left.mp (hX a b hne) (hidxX a) (hab ▸ hidxX b)
  have hsX_Φ : ∀ r : Fin D, ∃ v ∈ X r, 1 ≤ Φ (ι, idx) v := fun r ↦ by
    refine ⟨idx r, hidxX r, ?_⟩
    dsimp only [Φ]; rw [finsupp_sum_apply_mt, Finset.sum_eq_single r]
    · simp
    · intro j _ hjr; exact Finsupp.single_eq_of_ne (fun h ↦ hjr (hinj h.symm))
    · exact fun h ↦ (h (Finset.mem_univ r)).elim
  have hc_eq : P_X.coeff (Φ (ι, idx)) = P.coeff (Φ (ι, idx)) := by
    simp [P_X, coeff_polyRestrictPartition, hsX_Φ]
  rw [hc_eq]
  exact sum_signCount_eval_monomial_eq_prod_sub hX hidxX (fun r ↦ (ι r).1 + 1)
    (P.coeff (Φ (ι, idx))) y₀ y₁

private lemma biasUniform_tupleTensor_eq_decouple_avg {p n D k : ℕ} [Fact p.Prime]
    (hD : 2 ≤ D) {S : Finset (ZMod p)} (hSne : S.Nonempty)
    {X : Fin D → Finset (Fin n)} (hX : ∀ i j, i ≠ j → Disjoint (X i) (X j))
    (P : MvPolynomial (Fin n) (ZMod p)) (t : ZMod p) :
    let _ : Nonempty (↥S × ↥S) := ⟨(⟨hSne.choose, hSne.choose_spec⟩,
      ⟨hSne.choose, hSne.choose_spec⟩)⟩
    biasUniform t (fun x : Fin D → Fin n → (↥S × ↥S) ↦
      ∑ ι : Fin D → Fin k, (1 : ZMod p) *
        TensorRank.toMultilinearMap (tupleTensor X P ι)
          (fun r i ↦ powerDiffAlphabet S k (ι r) (x r i))) =
      (((S.card : ℂ) ^ (2 * n))⁻¹ *
        ∑ y₀ ∈ Fintype.piFinset (fun _ : Fin n ↦ S),
          ∑ y₁ ∈ Fintype.piFinset (fun _ : Fin n ↦ S),
            charOf p t (∑ ι : Fin D → Fin k,
              TensorRank.toMultilinearMap (tupleTensor X P ι)
                (fun r i ↦ (y₀ i) ^ ((ι r).1 + 1) - (y₁ i) ^ ((ι r).1 + 1)))) := by
  classical
  let u₀ : ↥S := ⟨hSne.choose, hSne.choose_spec⟩
  let _ : Nonempty (↥S × ↥S) := ⟨(u₀, u₀)⟩
  let Sig := ↥S × ↥S
  let emb : Fin n → Fin D × Fin n := fun i ↦
    if h : ∃ r : Fin D, i ∈ X r then (h.choose, i) else (⟨0, by omega⟩, i)
  have hemb_snd (i : Fin n) : (emb i).2 = i := by
    dsimp only [emb]; split_ifs <;> rfl
  have hemb_X {r : Fin D} {i : Fin n} (hi : i ∈ X r) : emb i = (r, i) := by
    have hex : ∃ r' : Fin D, i ∈ X r' := ⟨r, hi⟩
    dsimp only [emb]; rw [dite_eq_left hex]
    congr 1
    by_contra hne
    exact Finset.disjoint_left.mp (hX _ _ hne) hex.choose_spec hi
  let Rest := {q : Fin D × Fin n // emb q.2 ≠ q}
  let eAll : ((Fin n → Sig) × (Rest → Sig)) ≃ (Fin D → Fin n → Sig) :=
    { toFun := fun p r i ↦ if h : emb i = (r, i) then p.1 i else p.2 ⟨(r, i), h⟩
      invFun := fun x ↦ (fun i ↦ x (emb i).1 i, fun q ↦ x q.1.1 q.1.2)
      left_inv := fun ⟨y, w⟩ ↦ Prod.ext
        (funext fun i ↦ by
          have heq : emb i = ((emb i).1, i) := Prod.ext rfl (hemb_snd i)
          dsimp only; rw [dite_eq_left heq])
        (funext fun ⟨⟨r, i⟩, hq⟩ ↦ by
          dsimp only; rw [dite_eq_right hq])
      right_inv := fun x ↦ funext fun r ↦ funext fun i ↦ by
        dsimp only
        by_cases h : emb i = (r, i)
        · rw [dite_eq_left h]
          have hr : (emb i).1 = r := congrArg Prod.fst h
          rw [hr]
        · rw [dite_eq_right h] }
  have hm_indep (y : Fin n → Sig) (w : Rest → Sig) (ι : Fin D → Fin k) :
      TensorRank.toMultilinearMap (tupleTensor X P ι)
        (fun r i ↦ powerDiffAlphabet S k (ι r) (eAll (y, w) r i)) =
      TensorRank.toMultilinearMap (tupleTensor X P ι)
        (fun r i ↦ powerDiffAlphabet S k (ι r) (y i)) := by
    rw [TensorRank.toMultilinearMap_apply, TensorRank.toMultilinearMap_apply]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    rw [tupleTensor_apply]
    split_ifs with hidx
    · congr 1
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      have heq : emb (idx r) = (r, idx r) := hemb_X (hidx r)
      change powerDiffAlphabet S k (ι r)
        (if h : emb (idx r) = (r, idx r) then y (idx r) else w ⟨(r, idx r), h⟩) = _
      rw [dite_eq_left heq]
    · simp
  rw [biasUniform_def, Fintype.card_congr eAll.symm, Fintype.card_prod,
    ← eAll.sum_comp, Fintype.sum_prod_type]
  have hsum_w (y : Fin n → Sig) :
      (∑ w : Rest → Sig, charOf p t (∑ ι : Fin D → Fin k, (1 : ZMod p) *
        TensorRank.toMultilinearMap (tupleTensor X P ι)
          (fun r i ↦ powerDiffAlphabet S k (ι r) (eAll (y, w) r i)))) =
      (Fintype.card (Rest → Sig) : ℂ) *
        charOf p t (∑ ι : Fin D → Fin k,
          TensorRank.toMultilinearMap (tupleTensor X P ι)
            (fun r i ↦ powerDiffAlphabet S k (ι r) (y i))) := by
    simp_rw [hm_indep, one_mul]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp_rw [hsum_w, ← Finset.mul_sum]
  have hRest_ne : (Fintype.card (Rest → Sig) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Nat.cast_mul, mul_inv, mul_assoc,
    ← mul_assoc (Fintype.card (Rest → Sig) : ℂ)⁻¹, inv_mul_cancel₀ hRest_ne, one_mul]
  have hcard_Sig : (Fintype.card (Fin n → Sig) : ℂ) = (S.card : ℂ) ^ (2 * n) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod, Fintype.card_coe]
    push_cast; ring
  rw [hcard_Sig]
  congr 1
  let A := Fintype.piFinset (fun _ : Fin n ↦ S)
  let ePair : (Fin n → Sig) ≃ (↥A × ↥A) :=
    { toFun := fun y ↦
        (⟨fun i ↦ (y i).1.1, Fintype.mem_piFinset.mpr fun i ↦ (y i).1.2⟩,
         ⟨fun i ↦ (y i).2.1, Fintype.mem_piFinset.mpr fun i ↦ (y i).2.2⟩)
      invFun := fun q i ↦
        (⟨q.1.1 i, Fintype.mem_piFinset.mp q.1.2 i⟩,
         ⟨q.2.1 i, Fintype.mem_piFinset.mp q.2.2 i⟩)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← ePair.symm.sum_comp, Fintype.sum_prod_type]
  have hinner_A (y₀ : ↥A) :
      (∑ y₁ : ↥A, charOf p t (∑ ι : Fin D → Fin k,
        TensorRank.toMultilinearMap (tupleTensor X P ι)
          (fun r i ↦ powerDiffAlphabet S k (ι r) (ePair.symm (y₀, y₁) i)))) =
      ∑ y₁ ∈ Fintype.piFinset (fun _ : Fin n ↦ S), charOf p t (∑ ι : Fin D → Fin k,
        TensorRank.toMultilinearMap (tupleTensor X P ι)
          (fun r i ↦ (y₀.1 i) ^ ((ι r).1 + 1) - (y₁ i) ^ ((ι r).1 + 1))) := by
    rw [← Finset.sum_coe_sort A]; rfl
  simp_rw [hinner_A]
  rw [← Finset.sum_coe_sort A]

/-- **Case 2 bias contradiction** (`main.tex`, lines 898–932): if `P` has total degree at most `d`,
at most `D` distinct variables per monomial (`2 ≤ D ≤ d < p`), exponents at most `|S| - 1`
(`2 ≤ |S|`), and some nonzero profile part `P_{s_0}` whose `profileTensor` has essential partition
rank at least `Λ_D (⌊B_{D, p, k, |S|^2}(ε^{2^D} / 2)⌋ + 1)` where `k = min(d - 1, |S| - 1)`, then
`‖biasSet t S (eval · P)‖ < ε` for every `t ≠ 0`. -/
theorem norm_biasSet_lt_of_essentialPartitionRank_ge {p n D d : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    (hD : 2 ≤ D) (hDd : D ≤ d) (hdp : d < p) {S : Finset (ZMod p)} (hS : 2 ≤ S.card)
    {P : MvPolynomial (Fin n) (ZMod p)} (hdeg : P.totalDegree ≤ d) (hvars : HasAtMostVars D P)
    (hexp : ∀ u ∈ P.support, ∀ i, u i ≤ S.card - 1) {ε : ℝ} (hε : 0 < ε)
    {s₀ : Fin D → ℕ} (hs₀ : IsExpProfile s₀) (hne : polyProfilePart s₀ P ≠ 0)
    (hepr : disjointRankMinorsFn D
      (Nat.floor (multiAlphabetBound D p (min (d - 1) (S.card - 1)) (S.card ^ 2)
        (ε ^ (2 ^ D) / 2)) + 1) ≤ TensorRank.essentialPartitionRank (profileTensor s₀ P))
    {t : ZMod p} (ht : t ≠ 0) :
    ‖biasSet t S (fun x ↦ MvPolynomial.eval x P)‖ < ε := by
  classical
  set k := min (d - 1) (S.card - 1)
  have hk1 : 1 ≤ k := by dsimp only [k]; omega
  have hSk : k + 1 ≤ S.card := by dsimp only [k]; omega
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  let u_s : ↥S := ⟨hSne.choose, hSne.choose_spec⟩
  let _ : Nonempty (↥S × ↥S) := ⟨(u_s, u_s)⟩
  set B_thr : ℕ :=
    Nat.floor (multiAlphabetBound D p k (S.card ^ 2) (ε ^ (2 ^ D) / 2)) + 1
  obtain ⟨u₀, hu₀⟩ := MvPolynomial.support_nonempty.mpr hne
  obtain ⟨hu₀P, hu₀_match⟩ := (mem_support_polyProfilePart_iff s₀ P u₀).mp hu₀
  obtain ⟨g₀, hg₀_inj, hu₀_eq⟩ := matchesProfile_iff.mp hu₀_match
  obtain ⟨hs₀_pos, _⟩ := isExpProfile_iff.mp hs₀
  have hs₀_val : ∀ r : Fin D, u₀ (g₀ r) = s₀ r := fun r ↦ by
    rw [hu₀_eq, finsupp_sum_apply_mt, Finset.sum_eq_single r]
    · simp
    · intro j _ hjr; exact Finsupp.single_eq_of_ne (fun h ↦ hjr (hg₀_inj h.symm))
    · exact fun h ↦ (h (Finset.mem_univ r)).elim
  have hs₀_le_k : ∀ r : Fin D, s₀ r ≤ k := fun r ↦ by
    rw [← hs₀_val r]
    refine exp_bound_of_disjoint_monomial hD hg₀_inj ?_
      (fun j ↦ by rw [hs₀_val j]; exact hs₀_pos j)
      ((MvPolynomial.le_totalDegree hu₀P).trans hdeg) (hexp u₀ hu₀P) r
    calc u₀ = ∑ j : Fin D, Finsupp.single (g₀ j) (s₀ j) := hu₀_eq
      _ = ∑ j : Fin D, Finsupp.single (g₀ j) (u₀ (g₀ j)) :=
        Finset.sum_congr rfl fun j _ ↦ by rw [hs₀_val j]
  let ι₀ : Fin D → Fin k := fun r ↦ ⟨s₀ r - 1, by have := hs₀_pos r; have := hs₀_le_k r; omega⟩
  obtain ⟨X, hX, hpr_ge⟩ := TensorRank.le_disjointPartitionRank_iff.mp
    (disjoint_rank_minors_theorem hD (ZMod p) (Fin n) B_thr (profileTensor s₀ P) hepr)
  have hX' : ∀ i j, i ≠ j → Disjoint (X i) (X j) := fun _ _ hij ↦ hX hij
  let m_form : (Fin D → Fin k) →
      MultilinearMap (RingHom.id (ZMod p)) (fun _ : Fin D ↦ Fin n → ZMod p) (ZMod p) :=
    fun ι ↦ TensorRank.toMultilinearMap (tupleTensor X P ι)
  have _ := hDd
  have _ := hdp
  have hrestr_eq : (fun x : ∀ r : Fin D, X r ↦ profileTensor s₀ P (fun r ↦ (x r).1)) =
      fun x : ∀ r : Fin D, X r ↦
        ((profileStabCard s₀ : ZMod p)⁻¹ • tupleTensor X P ι₀) (fun r ↦ (x r).1) := by
    ext x
    have hinj : Function.Injective (fun r : Fin D ↦ (x r).1) :=
      fun a b (hab : (x a).1 = (x b).1) ↦ by
        by_contra hne_ab
        exact Finset.disjoint_left.mp (hX' a b hne_ab) (x a).2 (hab ▸ (x b).2)
    have hall : ∀ r : Fin D, (x r).1 ∈ X r := fun r ↦ (x r).2
    have hι₀ : (∑ r : Fin D, Finsupp.single (x r).1 ((ι₀ r).1 + 1)) =
        ∑ r : Fin D, Finsupp.single (x r).1 (s₀ r) :=
      Finset.sum_congr rfl fun r _ ↦ by
        dsimp only [ι₀]; have := hs₀_pos r; congr 1; omega
    rw [profileTensor_def, Pi.smul_apply, smul_eq_mul, tupleTensor_apply,
      ite_eq_left hinj, ite_eq_left hall, hι₀]
  have hrk_ι₀ :
      B_thr ≤ PaperLib.Function.partitionRank (TensorRank.ofMultilinearMap (m_form ι₀)) := by
    dsimp only [m_form]
    rw [TensorRank.ofMultilinearMap_toMultilinearMap]
    refine hpr_ge.trans ?_
    rw [hrestr_eq]
    exact (PaperLib.Function.partitionRank_comp_le
      ((profileStabCard s₀ : ZMod p)⁻¹ • tupleTensor X P ι₀) (fun r (u : X r) ↦ u.1)).trans
      (TensorRank.partitionRank_smul_le hD _ _)
  have hgt_bound : multiAlphabetBound D p k (S.card ^ 2) (ε ^ (2 ^ D) / 2) <
      (PaperLib.Function.partitionRank (TensorRank.ofMultilinearMap (m_form ι₀)) : ℝ) :=
    (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hrk_ι₀)
  have hcard_Sig : Fintype.card (↥S × ↥S) ≤ S.card ^ 2 := by
    rw [Fintype.card_prod, Fintype.card_coe, sq]
  have hC₀ : 1 ≤ S.card ^ 2 := by nlinarith
  have hma := norm_biasUniform_multiAlphabet_le_of_partitionRank hp hC₀ hD hk1 hcard_Sig
    (powerDiffAlphabet S k) (powerDiffAlphabet_nonspan hk1 hSk) (by positivity)
    m_form (fun _ ↦ 1) ι₀ one_ne_zero hgt_bound ht
  have hdec := norm_biasSet_eval_pow_le_decouple (by omega : 1 ≤ D) hSne hX' P t
  simp_rw [sum_signCount_polyRestrictPartition_eq_sum_tupleTensor hD hX' hdeg hvars hexp] at hdec
  have hre_eq : (((S.card : ℝ) ^ (2 * n))⁻¹ *
        (∑ y₀ ∈ Fintype.piFinset (fun _ : Fin n ↦ S),
          ∑ y₁ ∈ Fintype.piFinset (fun _ : Fin n ↦ S),
            charOf p t (∑ ι : Fin D → Fin k,
              m_form ι (fun r i ↦ (y₀ i) ^ ((ι r).1 + 1) - (y₁ i) ^ ((ι r).1 + 1)))).re) =
      (biasUniform t (fun x : Fin D → Fin n → (↥S × ↥S) ↦
        ∑ ι : Fin D → Fin k, (1 : ZMod p) *
          m_form ι (fun r i ↦ powerDiffAlphabet S k (ι r) (x r i)))).re := by
    rw [biasUniform_tupleTensor_eq_decouple_avg hD hSne hX' P t]
    have hcast : (((S.card : ℂ) ^ (2 * n))⁻¹) = ((((S.card : ℝ) ^ (2 * n))⁻¹ : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast, Complex.re_ofReal_mul]
  have hpow_le : ‖biasSet t S (fun x ↦ MvPolynomial.eval x P)‖ ^ (2 ^ D) ≤ ε ^ (2 ^ D) / 2 :=
    (hdec.trans_eq hre_eq).trans ((Complex.re_le_norm _).trans hma)
  by_contra hge
  push Not at hge
  have hpow_ge : ε ^ (2 ^ D) ≤ ‖biasSet t S (fun x ↦ MvPolynomial.eval x P)‖ ^ (2 ^ D) :=
    pow_le_pow_left₀ hε.le hge (2 ^ D)
  have hpos : 0 < ε ^ (2 ^ D) := pow_pos hε (2 ^ D)
  linarith

end DecoupledCaseTwo

/-! ### Single-variable ($D = 1$) base case -/

section SingleVarBaseCase

private lemma polyRankOn_le_singleVar_bound {p n d : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    (hdp : d < p) {S : Finset (ZMod p)} (hS : 2 ≤ S.card) {P : MvPolynomial (Fin n) (ZMod p)}
    (hdeg : P.totalDegree ≤ d) (hvars : HasAtMostVars 1 P) {ε : ℝ} (hε : 0 < ε)
    {t : ZMod p} (ht : t ≠ 0) (hbias : ε ≤ ‖biasSet t S (fun x ↦ MvPolynomial.eval x P)‖) :
    polyRankOn S P ≤ Nat.floor ((p : ℝ) ^ 3 * Real.log (ε⁻¹) / Real.pi ^ 2) + 1 := by
  classical
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨Q, hPQ, hQdegP, hQexp, hQdom⟩ := exists_agreesOn_degree_and_vars_le hSne P
  have hQvars : HasAtMostVars 1 Q := hQdom 1 hvars
  have hrk_le : polyRankOn S P ≤ polyRank Q := polyRankOn_le_of_agreesOn hQdegP hPQ
  have hQbias : ε ≤ ‖biasSet t S (fun x ↦ MvPolynomial.eval x Q)‖ := by
    rwa [← biasSet_congr t S (agreesOn_iff.mp hPQ)]
  set d₀ := Q.totalDegree
  rcases Nat.eq_zero_or_pos d₀ with hd₀0 | hd₀_pos
  · have hQdeg0 : Q.totalDegree = 0 := hd₀0
    have hQrk0 : polyRank Q = 0 := by rw [polyRank_def, hQdeg0, polyRankDeg_zero_deg]
    omega
  · have hQsupp_ne : Q.support.Nonempty := by
      by_contra he
      rw [Finset.not_nonempty_iff_eq_empty] at he
      have : Q.totalDegree = 0 := by simp [MvPolynomial.totalDegree, he]
      omega
    obtain ⟨u₀, hu₀, hu₀_sup⟩ := Q.support.exists_mem_eq_sup hQsupp_ne (fun u ↦ u.sum fun _ e ↦ e)
    have hu₀_sum : (u₀.sum fun _ e ↦ e) = d₀ := hu₀_sup.symm
    have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ by rw [h0, Finsupp.sum_zero_index] at hu₀_sum; omega
    obtain ⟨i₀, hi₀⟩ := Finsupp.support_nonempty_iff.mpr hu₀_ne
    have hu₀_card : u₀.support.card ≤ 1 := hasAtMostVars_iff.mp hQvars u₀ hu₀
    have hu₀_supp_eq : u₀.support = {i₀} :=
      (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hi₀)
        (by simpa only [Finset.card_singleton] using hu₀_card)).symm
    have hd₀_eq_u₀ : d₀ = u₀ i₀ := by
      rw [← hu₀_sum, Finsupp.sum, hu₀_supp_eq, Finset.sum_singleton]
    have hd₀_card : d₀ + 1 ≤ S.card := by
      have := hQexp u₀ hu₀ i₀
      omega
    have hd₀_lt_p : d₀ ≤ p - 1 := by
      have : d₀ ≤ d := hQdegP.trans hdeg
      omega
    let c : Fin n → Fin (d₀ + 1) → ZMod p := fun i j ↦
      if j.1 = 0 then (if i = i₀ then Q.coeff 0 else 0)
      else Q.coeff (Finsupp.single i j.1)
    have hQ_decomp : Q = ∑ i : Fin n, ∑ j : Fin (d₀ + 1),
        MvPolynomial.C (c i j) * (MvPolynomial.X i) ^ j.1 := by
      ext u
      rw [MvPolynomial.coeff_sum]
      simp_rw [MvPolynomial.coeff_sum, MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_apply,
        MvPolynomial.monomial_mul_monomial, zero_add, mul_one, MvPolynomial.coeff_monomial]
      by_cases hu0 : u = 0
      · subst hu0
        rw [Finset.sum_eq_single i₀]
        · rw [Finset.sum_eq_single ⟨0, by omega⟩]
          · simp [c]
          · intro j _ hj0
            have hne : j.1 ≠ 0 := fun h ↦ hj0 (Fin.ext h)
            have h0ne : Finsupp.single i₀ j.1 ≠ 0 := fun h ↦
              hne (by simpa using congrArg (· i₀) h)
            rw [ite_eq_right h0ne]
          · exact fun h ↦ (h (Finset.mem_univ _)).elim
        · intro i _ hii₀
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          by_cases hj0 : j.1 = 0
          · have hjs : Finsupp.single i j.1 = 0 := by simp [hj0]
            rw [ite_eq_left hjs]
            simp only [c, hj0, ↓reduceIte, hii₀]
          · have h0ne : Finsupp.single i j.1 ≠ 0 := fun h ↦
              hj0 (by simpa using congrArg (· i) h)
            rw [ite_eq_right h0ne]
        · exact fun h ↦ (h (Finset.mem_univ i₀)).elim
      · by_cases husupp : u ∈ Q.support
        · obtain ⟨i₁, hi₁⟩ := Finsupp.support_nonempty_iff.mpr hu0
          have huc1 : u.support.card ≤ 1 := hasAtMostVars_iff.mp hQvars u husupp
          have husupp1 : u.support = {i₁} :=
            (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hi₁)
              (by simpa only [Finset.card_singleton] using huc1)).symm
          have hu_single : u = Finsupp.single i₁ (u i₁) := by
            ext v; by_cases hv : v = i₁
            · subst hv; simp
            · rw [Finsupp.single_eq_of_ne hv]
              exact Finsupp.notMem_support_iff.mp (by simp [husupp1, hv])
          have hui₁_pos : 1 ≤ u i₁ := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi₁)
          have hui₁_le : u i₁ ≤ d₀ := by
            have hle := MvPolynomial.le_totalDegree husupp
            rwa [Finsupp.sum, husupp1, Finset.sum_singleton] at hle
          rw [Finset.sum_eq_single i₁]
          · rw [Finset.sum_eq_single ⟨u i₁, by omega⟩]
            · simp [c, Nat.ne_of_gt hui₁_pos, ← hu_single]
            · intro j _ hj
              have hne_single : Finsupp.single i₁ j.1 ≠ u := fun heq ↦ hj <| Fin.ext <| by
                have := congrArg (· i₁) heq
                simpa using this
              rw [ite_eq_right hne_single]
            · exact fun h ↦ (h (Finset.mem_univ _)).elim
          · intro i _ hii₁
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            have hne_single : Finsupp.single i j.1 ≠ u := fun heq ↦ by
              have hv := congrArg (· i₁) heq
              rw [Finsupp.single_eq_of_ne (Ne.symm hii₁)] at hv
              omega
            rw [ite_eq_right hne_single]
          · exact fun h ↦ (h (Finset.mem_univ i₁)).elim
        · have hc0 : Q.coeff u = 0 := MvPolynomial.notMem_support_iff.mp husupp
          rw [hc0]; symm
          refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
          by_cases heq : Finsupp.single i j.1 = u
          · subst heq
            have hj0 : j.1 ≠ 0 := fun h0 ↦ hu0 (by simp [h0])
            rw [ite_eq_left rfl]
            simp only [c, hj0, ↓reduceIte, hc0]
          · rw [ite_eq_right heq]
    have hexp_bound := norm_biasSet_singleVar_polyRank_le hp hd₀_pos hd₀_lt_p hd₀_card c
      hQ_decomp rfl ht
    have hlog := Real.log_le_log hε (hQbias.trans hexp_bound)
    rw [Real.log_exp] at hlog
    by_cases hQrk1 : polyRank Q ≤ 1
    · omega
    · have hsub_le : ((polyRank Q - 1 : ℕ) : ℝ) ≤
          (p : ℝ) ^ 3 * Real.log (ε⁻¹) / Real.pi ^ 2 := by
        rw [Nat.cast_sub (by omega : 1 ≤ polyRank Q), Nat.cast_one, Real.log_inv]
        have hpi_pos : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
        have hp3_pos : (0 : ℝ) < (p : ℝ) ^ 3 := by positivity
        have h1 : Real.pi ^ 2 * ((polyRank Q : ℝ) - 1) / (p : ℝ) ^ 3 ≤ -Real.log ε := by
          rw [neg_mul, neg_div] at hlog
          linarith
        have h2 : Real.pi ^ 2 * ((polyRank Q : ℝ) - 1) ≤ -Real.log ε * (p : ℝ) ^ 3 :=
          (div_le_iff₀ hp3_pos).mp h1
        rw [le_div_iff₀ hpi_pos]
        linarith
      have hfl : polyRank Q - 1 ≤ Nat.floor ((p : ℝ) ^ 3 * Real.log (ε⁻¹) / Real.pi ^ 2) :=
        Nat.le_floor hsub_le
      omega

end SingleVarBaseCase

/-! ### Quantitative threshold $H_{p, d, S}(\varepsilon)$ and Main Theorem (§5 & §1) -/

section MainInduction

/-- Union of all sorted `D`-variable exponent profiles of total degree `t ∈ [D, d]`. -/
def allProfiles (D d : ℕ) : Finset (Fin D → ℕ) :=
  (Finset.Icc D d).biUnion (expProfilesEq D)

lemma mem_allProfiles_iff {D d : ℕ} {s : Fin D → ℕ} :
    s ∈ allProfiles D d ↔ IsExpProfile s ∧ D ≤ ∑ j : Fin D, s j ∧ ∑ j : Fin D, s j ≤ d := by
  simp only [allProfiles, Finset.mem_biUnion, Finset.mem_Icc, mem_expProfilesEq_iff]
  constructor
  · rintro ⟨t, ⟨hDt, htd⟩, hs, rfl⟩; exact ⟨hs, hDt, htd⟩
  · rintro ⟨hs, hDs, hsd⟩; exact ⟨∑ j, s j, ⟨hDs, hsd⟩, hs, rfl⟩

/-- Inner recursive bound on `polyRankOn S P` by maximum variable count `D` per monomial. -/
noncomputable def polyBoundVars (polyPrev : ℝ → ℕ) (p d cardS : ℕ) : ℕ → ℝ → ℕ
  | 0, _ => 0
  | 1, ε => Nat.floor ((p : ℝ) ^ 3 * Real.log (ε⁻¹) / Real.pi ^ 2) + 1
  | D' + 2, ε =>
      let D := D' + 2
      let k := min (d - 1) (cardS - 1)
      let B := Nat.floor (multiAlphabetBound D p k (cardS ^ 2) (ε ^ (2 ^ D) / 2)) + 1
      let κ := disjointRankMinorsFn D B
      let m := (allProfiles D d).card * κ
      let ε' := ((p : ℝ) ^ (2 * m))⁻¹ * ε
      max (polyPrev ε) (polyBoundVars polyPrev p d cardS (D' + 1) ε' + m + 2)

/-- Outer recursive bound on `polyRankOn S P` by degree `d`. -/
noncomputable def polyBoundDeg (p cardS : ℕ) : ℕ → ℝ → ℕ
  | 0, _ => 0
  | d' + 1, ε => polyBoundVars (polyBoundDeg p cardS d') p (d' + 1) cardS (d' + 1) ε

/-- Quantitative rank bound $H_{p, d, S}(\varepsilon)$ for Theorem `\label{Main theorem}`
(`main.tex`, line 152). -/
noncomputable def polyEquidistBound {p : ℕ} (d : ℕ) (S : Finset (ZMod p)) (ε : ℝ) : ℕ :=
  polyBoundDeg p S.card d ε + 1

private lemma hasAtMostVars_C_mul {F : Type*} [CommSemiring F] {n D : ℕ} (a : F)
    {Q : MvPolynomial (Fin n) F} (hQ : HasAtMostVars D Q) :
    HasAtMostVars D (MvPolynomial.C a * Q) := by
  classical
  rw [hasAtMostVars_iff]
  intro u hu
  rw [MvPolynomial.C_mul'] at hu
  exact hasAtMostVars_iff.mp hQ u (MvPolynomial.support_smul hu)

private lemma polyRankOn_le_polyBoundVars {p n d : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    (hd1 : 1 ≤ d) (hdp : d < p) {S : Finset (ZMod p)} (hS : 2 ≤ S.card)
    {polyPrev : ℝ → ℕ}
    (hPrev : ∀ {ε : ℝ}, 0 < ε → ∀ {t : ZMod p}, t ≠ 0 →
      ∀ Q : MvPolynomial (Fin n) (ZMod p), Q.totalDegree ≤ d - 1 →
        ε ≤ ‖biasSet t S (fun x ↦ MvPolynomial.eval x Q)‖ → polyRankOn S Q ≤ polyPrev ε) :
    ∀ (D : ℕ), D ≤ d → ∀ {ε : ℝ}, 0 < ε → ∀ {t : ZMod p}, t ≠ 0 →
      ∀ P : MvPolynomial (Fin n) (ZMod p), P.totalDegree ≤ d → HasAtMostVars D P →
        ε ≤ ‖biasSet t S (fun x ↦ MvPolynomial.eval x P)‖ →
          polyRankOn S P ≤ polyBoundVars polyPrev p d S.card D ε
  | 0, _, _, _, _, _, P, _, hvars, _ => by
    have hdeg0 : P.totalDegree = 0 := by
      rw [MvPolynomial.totalDegree]
      refine Nat.eq_zero_of_le_zero <| Finset.sup_le fun u hu ↦ ?_
      have hc0 : u.support.card = 0 := Nat.eq_zero_of_le_zero (hasAtMostVars_iff.mp hvars u hu)
      have hu0 : u = 0 := Finsupp.support_eq_empty.mp (Finset.card_eq_zero.mp hc0)
      subst hu0; simp
    exact ((polyRankOn_le_polyRank S P).trans
      (by rw [polyRank_def, hdeg0, polyRankDeg_zero_deg])).trans (Nat.zero_le _)
  | 1, _, ε, hε, t, ht, P, hPdeg, hvars, hbias => by
    unfold polyBoundVars
    exact polyRankOn_le_singleVar_bound hp hdp hS hPdeg hvars hε ht hbias
  | D' + 2, hDd, ε, hε, t, ht, P, hPdeg, hvars, hbias => by
    classical
    unfold polyBoundVars
    set D := D' + 2
    set k := min (d - 1) (S.card - 1)
    set B := Nat.floor (multiAlphabetBound D p k (S.card ^ 2) (ε ^ (2 ^ D) / 2)) + 1
    set κ := disjointRankMinorsFn D B
    set m := (allProfiles D d).card * κ
    set ε' := ((p : ℝ) ^ (2 * m))⁻¹ * ε
    have hd2 : 2 ≤ d := by omega
    by_cases hex_low : ∃ P₁ : MvPolynomial (Fin n) (ZMod p), P₁.totalDegree < d ∧ AgreesOn S P P₁
    · obtain ⟨P₁, hP₁_lt, hPP₁⟩ := hex_low
      refine le_trans ?_ (le_max_left _ _)
      by_cases hleP : P₁.totalDegree ≤ P.totalDegree
      · obtain ⟨Q₁, hQ₁deg, hP₁Q₁, hQ₁rk⟩ := exists_polyRankOn S P₁
        have hbias₁ : ε ≤ ‖biasSet t S (fun x ↦ MvPolynomial.eval x P₁)‖ := by
          rwa [← biasSet_congr t S (agreesOn_iff.mp hPP₁)]
        exact (hQ₁rk ▸ polyRankOn_le_of_agreesOn (hQ₁deg.trans hleP)
          (agreesOn_trans hPP₁ hP₁Q₁)).trans (hPrev hε ht P₁ (by omega) hbias₁)
      · exact hPrev hε ht P (by omega) hbias
    · have hP_eq_d : P.totalDegree = d := by
        by_contra hne
        exact hex_low ⟨P, lt_of_le_of_ne hPdeg hne, agreesOn_refl S P⟩
      have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨P₁, hPP₁, hP₁_le, hP₁_exp, hP₁_dom⟩ := exists_agreesOn_degree_and_vars_le hSne P
      have hP₁_vars : HasAtMostVars D P₁ := hP₁_dom D hvars
      have hP₁_deg : P₁.totalDegree = d := by
        by_contra hne
        exact hex_low ⟨P₁, lt_of_le_of_ne (hP₁_le.trans hPdeg) hne, hPP₁⟩
      have hbias₁ : ε ≤ ‖biasSet t S (fun x ↦ MvPolynomial.eval x P₁)‖ := by
        rwa [← biasSet_congr t S (agreesOn_iff.mp hPP₁)]
      by_cases hcase2 : ∃ s₀ ∈ allProfiles D d,
          κ < TensorRank.essentialPartitionRank (profileTensor s₀ P₁)
      · obtain ⟨s₀, hs₀_mem, hgt_κ⟩ := hcase2
        have hs₀_prof : IsExpProfile s₀ := (mem_allProfiles_iff.mp hs₀_mem).1
        have hPs₀_ne : polyProfilePart s₀ P₁ ≠ 0 := fun h0 ↦ by
          have hT0 : profileTensor s₀ P₁ = 0 := by
            ext idx
            rw [profileTensor_def]
            split_ifs with hinj
            · have hm : MatchesProfile s₀ (∑ j : Fin D, Finsupp.single (idx j) (s₀ j)) :=
                matchesProfile_iff.mpr ⟨idx, hinj, rfl⟩
              have hc : P₁.coeff (∑ j : Fin D, Finsupp.single (idx j) (s₀ j)) = 0 := by
                have := congrArg (fun R ↦ R.coeff (∑ j : Fin D, Finsupp.single (idx j) (s₀ j))) h0
                simpa [coeff_polyProfilePart, hm] using this
              simp [hc]
            · rfl
          have hepr0 : TensorRank.essentialPartitionRank (profileTensor s₀ P₁) = 0 :=
            Nat.eq_zero_of_le_zero <| TensorRank.essentialPartitionRank_le_iff.mpr
              ⟨0, TensorRank.isDiagSupported_zero, by simp [hT0]⟩
          omega
        have hlt_ε := norm_biasSet_lt_of_essentialPartitionRank_ge hp (by omega) hDd hdp hS
          hP₁_deg.le hP₁_vars hP₁_exp hε hs₀_prof hPs₀_ne hgt_κ.le ht
        linarith
      · push Not at hcase2
        have hbiU_eq : (∑ t' ∈ Finset.Icc D d, ∑ s ∈ expProfilesEq D t', polyProfilePart s P₁) =
            ∑ s ∈ allProfiles D d, polyProfilePart s P₁ := by
          rw [allProfiles, Finset.sum_biUnion]
          intro t₁ _ t₂ _ hne_t
          refine Finset.disjoint_left.mpr fun s hs₁ hs₂ ↦ hne_t ?_
          exact (mem_expProfilesEq_iff.mp hs₁).2.symm.trans (mem_expProfilesEq_iff.mp hs₂).2
        let P_rem := P₁ - ∑ s ∈ allProfiles D d, polyProfilePart s P₁
        have hrem_vars : HasAtMostVars (D' + 1) P_rem := by
          dsimp only [P_rem]
          rw [← hbiU_eq]
          exact hasAtMostVars_sub_sum_polyProfilePart (by omega : 1 ≤ D) hP₁_deg.le hP₁_vars
        have hrem_deg : P_rem.totalDegree ≤ d :=
          (MvPolynomial.totalDegree_sub _ _).trans (max_le hP₁_deg.le
            (MvPolynomial.totalDegree_finsetSum_le fun s hs ↦
              (totalDegree_polyProfilePart_le s P₁).trans (mem_allProfiles_iff.mp hs).2.2))
        have hfac_all : ∀ s : ↥(allProfiles D d),
            ∃ (V : MvPolynomial (Fin n) (ZMod p)) (Q R : Fin κ → MvPolynomial (Fin n) (ZMod p)),
              polyProfilePart s.1 P₁ = V + ∑ i : Fin κ, Q i * R i ∧
                V.totalDegree ≤ d ∧ HasAtMostVars (D' + 1) V ∧
                (∀ i, (Q i).totalDegree < d) ∧ (∀ i, (R i).totalDegree < d) ∧
                (∀ i, (Q i).totalDegree + (R i).totalDegree ≤ d) ∧
                (∀ i, HasAtMostVars (D' + 1) (Q i)) ∧ (∀ i, HasAtMostVars (D' + 1) (R i)) := by
          intro ⟨s, hs⟩
          obtain ⟨hs_prof, _, hsd⟩ := mem_allProfiles_iff.mp hs
          have hstab := profileStabCard_cast_ne_zero (p := p) (lt_of_le_of_lt hDd hdp) s
          obtain ⟨V, Q, R, hEq, _, hV_deg, hV_vars, hQ_lt, hR_lt, hQR_le, hQ_vars, hR_vars⟩ :=
            exists_diag_and_factors_of_essentialPartitionRank_le (by omega) hs_prof hstab P₁
              (hcase2 s hs)
          exact ⟨V, Q, R, hEq, hV_deg.trans hsd, hV_vars,
            fun i ↦ (hQ_lt i).trans_le hsd, fun i ↦ (hR_lt i).trans_le hsd,
            fun i ↦ (hQR_le i).trans hsd, hQ_vars, hR_vars⟩
        choose V_s Q_s R_s hVQR using hfac_all
        let P_new : MvPolynomial (Fin n) (ZMod p) :=
          P_rem + ∑ s : ↥(allProfiles D d), V_s s
        have hP_new_vars : HasAtMostVars (D' + 1) P_new :=
          hasAtMostVars_add hrem_vars (hasAtMostVars_sum _ _ fun s _ ↦ (hVQR s).2.2.1)
        have hP_new_deg : P_new.totalDegree ≤ d :=
          (MvPolynomial.totalDegree_add _ _).trans
            (max_le hrem_deg (MvPolynomial.totalDegree_finsetSum_le fun s _ ↦ (hVQR s).2.1))
        let eProf : Fin (allProfiles D d).card ≃ ↥(allProfiles D d) :=
          (Fintype.equivFinOfCardEq (Fintype.card_coe (allProfiles D d))).symm
        let ePair : Fin m ≃ (Fin (allProfiles D d).card × Fin κ) := finProdFinEquiv.symm
        let Q_vec : Fin m → MvPolynomial (Fin n) (ZMod p) :=
          fun r ↦ Q_s (eProf (ePair r).1) (ePair r).2
        let R_vec : Fin m → MvPolynomial (Fin n) (ZMod p) :=
          fun r ↦ R_s (eProf (ePair r).1) (ePair r).2
        have hQ_vec_lt (r : Fin m) : (Q_vec r).totalDegree < d :=
          (hVQR (eProf (ePair r).1)).2.2.2.1 (ePair r).2
        have hR_vec_lt (r : Fin m) : (R_vec r).totalDegree < d :=
          (hVQR (eProf (ePair r).1)).2.2.2.2.1 (ePair r).2
        have hQR_vec_le (r : Fin m) : (Q_vec r).totalDegree + (R_vec r).totalDegree ≤ d :=
          (hVQR (eProf (ePair r).1)).2.2.2.2.2.1 (ePair r).2
        have hQ_vec_vars (r : Fin m) : HasAtMostVars (D' + 1) (Q_vec r) :=
          (hVQR (eProf (ePair r).1)).2.2.2.2.2.2.1 (ePair r).2
        have hR_vec_vars (r : Fin m) : HasAtMostVars (D' + 1) (R_vec r) :=
          (hVQR (eProf (ePair r).1)).2.2.2.2.2.2.2 (ePair r).2
        have hP₁_decomp : P₁ = P_new + ∑ r : Fin m, Q_vec r * R_vec r := by
          have hsum_QR : (∑ s : ↥(allProfiles D d), ∑ i : Fin κ, Q_s s i * R_s s i) =
              ∑ r : Fin m, Q_vec r * R_vec r := by
            rw [← eProf.sum_comp, ← Fintype.sum_prod_type
              (f := fun p : _ × _ ↦ Q_s (eProf p.1) p.2 * R_s (eProf p.1) p.2), ← ePair.sum_comp]
          have hsum_Ps : (∑ s ∈ allProfiles D d, polyProfilePart s P₁) =
              (∑ s : ↥(allProfiles D d), V_s s) + ∑ r : Fin m, Q_vec r * R_vec r := by
            rw [← Finset.sum_coe_sort (allProfiles D d), ← hsum_QR, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun s _ ↦ (hVQR s).1
          dsimp only [P_new, P_rem]
          rw [hsum_Ps]
          ring
        let e2m : (Fin m ⊕ Fin m) ≃ Fin (2 * m) :=
          (Equiv.sumCongr (Equiv.refl _) (Equiv.refl _)).trans
            (finSumFinEquiv.trans (finCongr (Nat.two_mul m).symm))
        let f_2m : Fin (2 * m) → (Fin n → ZMod p) → ZMod p := fun j x ↦
          match e2m.symm j with
          | Sum.inl r => MvPolynomial.eval x (Q_vec r)
          | Sum.inr r => MvPolynomial.eval x (R_vec r)
        let F_comb : (Fin (2 * m) → ZMod p) → ZMod p := fun z ↦
          ∑ r : Fin m, z (e2m (Sum.inl r)) * z (e2m (Sum.inr r))
        have heval_P₁ : (fun x : Fin n → ZMod p ↦ MvPolynomial.eval x P₁) =
            fun x ↦ MvPolynomial.eval x P_new + F_comb (fun j ↦ f_2m j x) := by
          ext x
          rw [hP₁_decomp, map_add, map_sum]
          congr 1
          dsimp only [F_comb]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          simp [f_2m, map_mul]
        rw [heval_P₁] at hbias₁
        obtain ⟨α, hα_bias⟩ := exists_linearComb_biasSet_ge S
          (fun x ↦ MvPolynomial.eval x P_new) f_2m F_comb ht hbias₁
        let L_lin : MvPolynomial (Fin n) (ZMod p) :=
          ∑ r : Fin m, (MvPolynomial.C (α (e2m (Sum.inl r))) * Q_vec r +
            MvPolynomial.C (α (e2m (Sum.inr r))) * R_vec r)
        let P_new' : MvPolynomial (Fin n) (ZMod p) := P_new + L_lin
        have heval_P_new' :
            (fun x ↦ MvPolynomial.eval x P_new + ∑ j : Fin (2 * m), α j * f_2m j x) =
            fun x ↦ MvPolynomial.eval x P_new' := by
          ext x
          conv_rhs => dsimp only [P_new', L_lin]; rw [map_add, map_sum]
          conv_lhs => arg 2; rw [← e2m.sum_comp, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
          congr 1
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          simp [f_2m]
        rw [heval_P_new'] at hα_bias
        have hL_lt_d : L_lin.totalDegree < d := by
          dsimp only [L_lin]
          refine (MvPolynomial.totalDegree_finsetSum_le (d := d - 1) fun r _ ↦ ?_).trans_lt ?_
          · refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
            · exact (MvPolynomial.totalDegree_mul _ _).trans
                (by simp only [MvPolynomial.totalDegree_C, zero_add]
                    exact Nat.le_sub_one_of_lt (hQ_vec_lt r))
            · exact (MvPolynomial.totalDegree_mul _ _).trans
                (by simp only [MvPolynomial.totalDegree_C, zero_add]
                    exact Nat.le_sub_one_of_lt (hR_vec_lt r))
          · omega
        have hP_new'_deg : P_new'.totalDegree ≤ d :=
          (MvPolynomial.totalDegree_add _ _).trans (max_le hP_new_deg hL_lt_d.le)
        have hP_new'_vars : HasAtMostVars (D' + 1) P_new' :=
          hasAtMostVars_add hP_new_vars <| hasAtMostVars_sum _ _ fun r _ ↦
            hasAtMostVars_add (hasAtMostVars_C_mul _ (hQ_vec_vars r))
              (hasAtMostVars_C_mul _ (hR_vec_vars r))
        have hε'_pos : 0 < ε' := by dsimp only [ε']; positivity
        have hih_rk := polyRankOn_le_polyBoundVars hp hd1 hdp hS hPrev (D' + 1) (by omega)
          hε'_pos ht P_new' hP_new'_deg hP_new'_vars hα_bias
        obtain ⟨W, hW_deg, hW_agrees, hW_rk⟩ := exists_polyRankOn S P_new'
        let Q_sum := ∑ r : Fin m, Q_vec r * R_vec r
        let P_approx := (W + Q_sum) + (-L_lin)
        have hQ_sum_deg : Q_sum.totalDegree ≤ d :=
          MvPolynomial.totalDegree_finsetSum_le fun r _ ↦
            (MvPolynomial.totalDegree_mul _ _).trans (hQR_vec_le r)
        have hW_le_d : W.totalDegree ≤ d := hW_deg.trans hP_new'_deg
        have hP_approx_le : P_approx.totalDegree ≤ d :=
          (MvPolynomial.totalDegree_add _ _).trans (max_le
            ((MvPolynomial.totalDegree_add _ _).trans (max_le hW_le_d hQ_sum_deg))
            (by simpa [MvPolynomial.totalDegree_neg] using hL_lt_d.le))
        have hPP_approx : AgreesOn S P P_approx := agreesOn_iff.mpr fun x hx ↦ by
          rw [agreesOn_iff.mp hPP₁ x hx, hP₁_decomp]
          dsimp only [P_approx, Q_sum]
          simp only [map_add, map_neg, ← agreesOn_iff.mp hW_agrees x hx]
          dsimp only [P_new']
          simp only [map_add]
          ring
        have hP_approx_eq_d : P_approx.totalDegree = d := by
          by_contra hne
          exact hex_low ⟨P_approx, lt_of_le_of_ne hP_approx_le hne, hPP_approx⟩
        have hW_rk_d : polyRankDeg d W ≤ polyRankOn S P_new' + 1 := by
          rcases eq_or_lt_of_le hW_le_d with hWeq | hWlt
          · rw [← hW_rk, polyRank_def, hWeq]; exact Nat.le_succ _
          · exact (polyRankDeg_of_totalDegree_lt hd2 hWlt).trans (by omega)
        have hQ_sum_rk : polyRankDeg d Q_sum ≤ m := by
          rw [polyRankDeg_le_iff hQ_sum_deg, hasPolyRankDegLe_iff_of_two_le hd2]
          exact ⟨Q_vec, R_vec, hQ_vec_lt, hR_vec_lt, hQR_vec_le, rfl⟩
        have hL_rk : polyRankDeg d (-L_lin) ≤ 1 :=
          polyRankDeg_of_totalDegree_lt hd2 (by simpa [MvPolynomial.totalDegree_neg] using hL_lt_d)
        have happrox_rk : polyRank P_approx ≤ polyRankOn S P_new' + m + 2 := by
          rw [polyRank_def, hP_approx_eq_d]
          have hWQ_deg : (W + Q_sum).totalDegree ≤ d :=
            (MvPolynomial.totalDegree_add _ _).trans (max_le hW_le_d hQ_sum_deg)
          have hnegL_deg : (-L_lin).totalDegree ≤ d :=
            (MvPolynomial.totalDegree_neg L_lin).le.trans hL_lt_d.le
          have h1 := polyRankDeg_add_le hd2 hWQ_deg hnegL_deg
          have h2 := polyRankDeg_add_le hd2 hW_le_d hQ_sum_deg
          dsimp only [P_approx]
          omega
        have hrk_P : polyRankOn S P ≤ polyRank P_approx :=
          polyRankOn_le_of_agreesOn (hP_approx_eq_d ▸ hP_eq_d.symm ▸ le_rfl) hPP_approx
        exact le_trans (hrk_P.trans (happrox_rk.trans
          (Nat.add_le_add_right (Nat.add_le_add_right hih_rk m) 2))) (le_max_right _ _)

private lemma polyRankOn_le_polyBoundDeg {p n : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    {S : Finset (ZMod p)} (hS : 2 ≤ S.card) :
    ∀ (d : ℕ), d < p → ∀ {ε : ℝ}, 0 < ε → ∀ {t : ZMod p}, t ≠ 0 →
      ∀ P : MvPolynomial (Fin n) (ZMod p), P.totalDegree ≤ d →
        ε ≤ ‖biasSet t S (fun x ↦ MvPolynomial.eval x P)‖ →
          polyRankOn S P ≤ polyBoundDeg p S.card d ε
  | 0, _, _, _, _, _, P, hPdeg, _ => by
    exact ((polyRankOn_le_polyRank S P).trans
      (by rw [polyRank_def, Nat.eq_zero_of_le_zero hPdeg, polyRankDeg_zero_deg])).trans
      (Nat.zero_le _)
  | d' + 1, hdp, ε, hε, t, ht, P, hPdeg, hbias => by
    unfold polyBoundDeg
    exact polyRankOn_le_polyBoundVars hp (by omega) hdp hS
      (fun {_} hε' {_} ht' Q hQdeg hQbias ↦
        polyRankOn_le_polyBoundDeg hp hS d' (by omega) hε' ht' Q hQdeg hQbias)
      (d' + 1) le_rfl hε ht P hPdeg (hasAtMostVars_of_totalDegree_le hPdeg) hbias

private lemma biasSet_univ_degree_one_eq_zero {p n : ℕ} [Fact p.Prime] {t : ZMod p} (ht : t ≠ 0)
    {P : MvPolynomial (Fin n) (ZMod p)} (hP : P.totalDegree = 1) :
    biasSet t Finset.univ (fun x ↦ MvPolynomial.eval x P) = 0 := by
  classical
  have hsupp_ne : P.support.Nonempty := by
    by_contra he
    rw [Finset.not_nonempty_iff_eq_empty] at he
    have : P.totalDegree = 0 := by simp [MvPolynomial.totalDegree, he]
    omega
  obtain ⟨u₀, hu₀, hu₀_sup⟩ := P.support.exists_mem_eq_sup hsupp_ne (fun u ↦ u.sum fun _ e ↦ e)
  have hu₀_sum : (u₀.sum fun _ e ↦ e) = 1 := hu₀_sup.symm.trans hP
  have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ by rw [h0, Finsupp.sum_zero_index] at hu₀_sum; omega
  obtain ⟨i₀, hi₀⟩ := Finsupp.support_nonempty_iff.mpr hu₀_ne
  have hi₀_eq1 : u₀ i₀ = 1 := le_antisymm
    (hu₀_sum ▸ Finset.single_le_sum (f := fun i ↦ u₀ i) (fun _ _ ↦ Nat.zero_le _) hi₀)
    (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi₀))
  have hu₀_single : u₀ = Finsupp.single i₀ 1 := by
    ext j; by_cases hji : j = i₀
    · subst hji; simp [hi₀_eq1]
    · rw [Finsupp.single_eq_of_ne hji]
      by_contra hne
      have hj : j ∈ u₀.support := Finsupp.mem_support_iff.mpr hne
      have hpair : u₀ j + u₀ i₀ ≤ u₀.sum fun _ e ↦ e := by
        rw [← Finset.sum_pair hji]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun v hv ↦ ?_) (fun _ _ _ ↦ Nat.zero_le _)
        rcases Finset.mem_insert.mp hv with rfl | hv1
        · exact hj
        · rw [Finset.mem_singleton.mp hv1]; exact hi₀
      have : 1 ≤ u₀ j := Nat.one_le_iff_ne_zero.mpr hne
      omega
  have hai₀_ne : P.coeff (Finsupp.single i₀ 1) ≠ 0 :=
    MvPolynomial.mem_support_iff.mp (hu₀_single ▸ hu₀)
  let l : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p :=
    ∑ i : Fin n, P.coeff (Finsupp.single i 1) • LinearMap.proj i
  have hl_i₀ : l (Pi.single i₀ 1) = P.coeff (Finsupp.single i₀ 1) := by
    simp [l, Pi.single_apply]
  let ψ : AddChar (Fin n → ZMod p) ℂ := (charOf p t).compAddMonoidHom l.toAddMonoidHom
  have hψ_ne : ψ ≠ 1 := by
    refine AddChar.ne_one_iff.mpr ⟨(P.coeff (Finsupp.single i₀ 1))⁻¹ • Pi.single i₀ 1, ?_⟩
    change charOf p t (l ((P.coeff (Finsupp.single i₀ 1))⁻¹ • Pi.single i₀ 1)) ≠ 1
    rw [map_smul, hl_i₀, smul_eq_mul, inv_mul_cancel₀ hai₀_ne]
    obtain ⟨x, hx⟩ := AddChar.ne_one_iff.mp (charOf_ne_one_of_ne_zero ht)
    intro h1
    have hpow : ∀ m : ℕ, charOf p t (m : ZMod p) = 1 := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih => rw [Nat.cast_succ, AddChar.map_add_eq_mul, ih, h1, one_mul]
    exact hx (by simpa [ZMod.natCast_zmod_val] using hpow x.val)
  rw [biasSet_def]
  have hpi : Fintype.piFinset (fun _ : Fin n ↦ (Finset.univ : Finset (ZMod p))) = Finset.univ := by
    ext x; simp
  rw [hpi]
  have hsum : (∑ x : Fin n → ZMod p, charOf p t (MvPolynomial.eval x P)) =
      charOf p t (P.coeff 0) * ∑ x : Fin n → ZMod p, ψ x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [eval_eq_affine_of_totalDegree_le_one hP.le x]
    have hl_eq : (∑ i : Fin n, P.coeff (Finsupp.single i 1) * x i) = l x := by simp [l]
    rw [hl_eq, AddChar.map_add_eq_mul]
    rfl
  rw [hsum, AddChar.sum_eq_zero_of_ne_one hψ_ne, mul_zero, mul_zero]

/-- **Theorem 1.4 (`Main theorem`, `main.tex`, line 152)**: for every integer $d \ge 1$, prime
$p > d$, nonempty subset $S \subseteq \mathbb{Z}/p\mathbb{Z}$, $\varepsilon > 0$, degree-$d$
polynomial $P : (\mathbb{Z}/p\mathbb{Z})^n \to \mathbb{Z}/p\mathbb{Z}$, and nontrivial additive
character $\chi \ne 1$ satisfying $|\mathrm{bias}_{\chi, S}(P)| \ge \varepsilon$, both the
restricted rank $\mathrm{rk}_S(P)$ and the degree-$d$ restricted rank $\mathrm{rk}_{d, S}(P)$ are at
most `polyEquidistBound d S ε`. -/
theorem main_theorem {p n d : ℕ} [Fact p.Prime] (hd : 1 ≤ d) (hdp : d < p)
    {S : Finset (ZMod p)} (hS : S.Nonempty) {ε : ℝ} (hε : 0 < ε)
    {P : MvPolynomial (Fin n) (ZMod p)} (hP : P.totalDegree = d)
    {χ : AddChar (ZMod p) ℂ} (hχ : χ ≠ 1)
    (hbias : ε ≤ ‖biasCharSet χ S (fun x ↦ MvPolynomial.eval x P)‖) :
    polyRankOn S P ≤ polyEquidistBound d S ε ∧
      polyRankDegOn d S P ≤ polyEquidistBound d S ε := by
  obtain ⟨t, ht, rfl⟩ := exists_charOf_eq_of_ne_one hχ
  rw [biasCharSet_def, ← biasSet_def] at hbias
  suffices hrk : polyRankOn S P ≤ polyBoundDeg p S.card d ε by
    exact ⟨hrk.trans (Nat.le_succ _),
      (polyRankDegOn_le_polyRankOn_add_one hP.le).trans (Nat.add_le_add_right hrk 1)⟩
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hS.card_pos) with hcard1 | hcard2
  · obtain ⟨s₀, hs₀⟩ := Finset.card_eq_one.mp hcard1.symm
    subst hs₀
    let c₀ := MvPolynomial.eval (fun _ : Fin n ↦ s₀) P
    have hagg : AgreesOn {s₀} P (MvPolynomial.C c₀) := agreesOn_iff.mpr fun x hx ↦ by
      have hx_eq : x = fun _ ↦ s₀ := funext fun i ↦ Finset.mem_singleton.mp (hx i)
      subst hx_eq; simp [c₀]
    have hc_rk : polyRank (MvPolynomial.C c₀ : MvPolynomial (Fin n) (ZMod p)) = 0 := by
      rw [polyRank_def, MvPolynomial.totalDegree_C, polyRankDeg_zero_deg]
    have hrk0 : polyRankOn {s₀} P ≤ 0 :=
      hc_rk ▸ polyRankOn_le_of_agreesOn (by simp) hagg
    omega
  · rcases eq_or_lt_of_le (Fact.out : p.Prime).two_le with hp2 | hp3
    · subst hp2
      have hd1 : d = 1 := by omega
      subst hd1
      have hSuniv : S = Finset.univ :=
        Finset.eq_univ_of_card S (le_antisymm (Finset.card_le_univ S)
          (by simp only [ZMod.card]; omega))
      subst hSuniv
      rw [biasSet_univ_degree_one_eq_zero ht hP, norm_zero] at hbias
      linarith
    · exact polyRankOn_le_polyBoundDeg hp3 hcard2 d hdp hε ht P hP.le hbias

/-- Companion to `main_theorem` including the chain inequality `rk_{d, S}(P) ≤ rk_S(P)` whenever
`P` does not agree on $S^n$ with a nonzero constant
(`Defs.polyRankDegOn_le_polyRankOn_of_not_const`). -/
theorem main_theorem_not_const {p n d : ℕ} [Fact p.Prime] (hd : 1 ≤ d) (hdp : d < p)
    {S : Finset (ZMod p)} (hS : S.Nonempty) {ε : ℝ} (hε : 0 < ε)
    {P : MvPolynomial (Fin n) (ZMod p)} (hP : P.totalDegree = d)
    (hconst : ∀ c : ZMod p, c ≠ 0 → ¬ AgreesOn S P (MvPolynomial.C c))
    {χ : AddChar (ZMod p) ℂ} (hχ : χ ≠ 1)
    (hbias : ε ≤ ‖biasCharSet χ S (fun x ↦ MvPolynomial.eval x P)‖) :
    polyRankDegOn d S P ≤ polyRankOn S P ∧ polyRankOn S P ≤ polyEquidistBound d S ε :=
  ⟨polyRankDegOn_le_polyRankOn_of_not_const hP.le hconst,
    (main_theorem hd hdp hS hε hP hχ hbias).1⟩

/-- Concrete non-vacuity witness for `main_theorem`: for $p = 5$, $d = 2$, $n = 1$,
$S = \{1, 4\} \subseteq \mathbb{Z}/5\mathbb{Z}$, and $P(X_0) = X_0^2$, all hypotheses of
`main_theorem` hold with $\varepsilon = 1$ and $\chi = \text{charOf } 5\ 1$. -/
theorem main_theorem_witness :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let S : Finset (ZMod 5) := {1, 4}
    let P : MvPolynomial (Fin 1) (ZMod 5) := (MvPolynomial.X 0) ^ 2
    P.totalDegree = 2 ∧
      1 ≤ ‖biasCharSet (charOf 5 1) S (fun x ↦ MvPolynomial.eval x P)‖ ∧
      polyRankOn S P ≤ polyEquidistBound 2 S 1 ∧
      polyRankDegOn 2 S P ≤ polyEquidistBound 2 S 1 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let S : Finset (ZMod 5) := {1, 4}
  let P : MvPolynomial (Fin 1) (ZMod 5) := (MvPolynomial.X 0) ^ 2
  have hP_deg : P.totalDegree = 2 := by
    dsimp only [P]
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.totalDegree_monomial _ one_ne_zero,
      Finsupp.sum_single_index rfl]
  have hbias_eq : ‖biasCharSet (charOf 5 1) S (fun x ↦ MvPolynomial.eval x P)‖ = 1 := by
    rw [biasCharSet_def]
    have hconst : ∀ x ∈ Fintype.piFinset (fun _ : Fin 1 ↦ S),
        charOf 5 1 (MvPolynomial.eval x P) = charOf 5 1 1 := fun x hx ↦ by
      have hx0 : x 0 ∈ S := Fintype.mem_piFinset.mp hx 0
      dsimp only [P, S] at hx0 ⊢
      rw [map_pow, MvPolynomial.eval_X]
      rcases Finset.mem_insert.mp hx0 with h1 | h4
      · rw [h1]; norm_num
      · rw [Finset.mem_singleton.mp h4]; congr 1; decide
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Fintype.card_piFinset,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one, pow_one, nsmul_eq_mul]
    have hS_ne : (S.card : ℂ) ≠ 0 := by
      have hSc : S.card = 2 := by decide
      rw [hSc]; norm_num
    rw [← mul_assoc, inv_mul_cancel₀ hS_ne, one_mul, norm_charOf]
  have hχ : charOf 5 1 ≠ 1 := charOf_ne_one_of_ne_zero (by decide)
  have hSne : S.Nonempty := ⟨1, by simp [S]⟩
  have hm := main_theorem (by decide : 1 ≤ 2) (by decide : 2 < 5) hSne zero_lt_one hP_deg hχ
    (le_of_eq hbias_eq.symm)
  exact ⟨hP_deg, le_of_eq hbias_eq.symm, hm.1, hm.2⟩

end MainInduction

/-! ### Deduction of the Theorem of Green and Tao (`main.tex`, Theorem 1.1, line 91) -/

section GreenTao

/-- Any polynomial over a field `F` whose total degree is strictly less than `|S|` and that
vanishes on `S^n` is the zero polynomial. -/
theorem eq_zero_of_eval_eq_zero_of_totalDegree_lt {F : Type*} [Field F] {S : Finset F} :
    ∀ {n : ℕ} {R : MvPolynomial (Fin n) F},
      R.totalDegree < S.card →
      (∀ x : Fin n → F, (∀ i : Fin n, x i ∈ S) → MvPolynomial.eval x R = 0) →
      R = 0
  | 0, R, hdeg, heval => by
    classical
    have hSne : S.Nonempty := Finset.card_pos.mp (Nat.zero_lt_of_lt hdeg)
    have h0 := heval Fin.elim0 (fun i ↦ i.elim0)
    ext u
    have hu0 : u = 0 := Subsingleton.elim u 0
    subst hu0
    have hR_C : R = MvPolynomial.C (R.coeff 0) := by
      ext v; rw [Subsingleton.elim v 0]; simp
    rw [hR_C, MvPolynomial.eval_C] at h0
    simp [h0]
  | n + 1, R, hdeg, heval => by
    classical
    let D := R.totalDegree
    let sliceCoeff (m : ℕ) : MvPolynomial (Fin n) F :=
      ∑ u ∈ R.support.filter (fun u ↦ u 0 = m),
        MvPolynomial.monomial (u.comapDomain Fin.succ (Fin.succ_injective n).injOn) (R.coeff u)
    have hslice_deg (m : ℕ) : (sliceCoeff m).totalDegree < S.card := by
      refine lt_of_le_of_lt (MvPolynomial.totalDegree_finsetSum_le fun u hu ↦ ?_) hdeg
      refine Finset.sup_le fun w hw ↦ ?_
      have hw_eq : w = u.comapDomain Fin.succ (Fin.succ_injective n).injOn := by
        by_contra hne
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial,
          ite_eq_right_iff.mpr fun h ↦ (hne h.symm).elim] at hw
        exact hw rfl
      rw [hw_eq]
      have huR : u ∈ R.support := (Finset.mem_filter.mp hu).1
      have hle_u : ((u.comapDomain Fin.succ (Fin.succ_injective n).injOn).sum fun _ e ↦ e) ≤
          u.sum fun _ e ↦ e := by
        rw [Finsupp.sum, Finsupp.sum]
        have hmap_sub : ((u.comapDomain Fin.succ (Fin.succ_injective n).injOn).support.map
            ⟨Fin.succ, Fin.succ_injective n⟩) ⊆ u.support := fun v hv ↦ by
          rcases Finset.mem_map.mp hv with ⟨j, hj, rfl⟩
          simpa [Finsupp.comapDomain_apply] using hj
        calc (∑ j ∈ (u.comapDomain Fin.succ (Fin.succ_injective n).injOn).support,
                (u.comapDomain Fin.succ (Fin.succ_injective n).injOn) j)
            = ∑ v ∈ (u.comapDomain Fin.succ (Fin.succ_injective n).injOn).support.map
                ⟨Fin.succ, Fin.succ_injective n⟩, u v := by
              rw [Finset.sum_map]; simp [Finsupp.comapDomain_apply]
          _ ≤ ∑ v ∈ u.support, u v :=
              Finset.sum_le_sum_of_subset_of_nonneg hmap_sub (fun _ _ _ ↦ Nat.zero_le _)
      exact hle_u.trans (MvPolynomial.le_totalDegree huR)
    have hslice_eval (m : ℕ) (x' : Fin n → F) (hx' : ∀ j, x' j ∈ S) :
        MvPolynomial.eval x' (sliceCoeff m) = 0 := by
      by_cases hm_gt : D < m
      · have hempty : R.support.filter (fun u ↦ u 0 = m) = ∅ :=
          Finset.filter_eq_empty_iff.mpr fun u hu h0 ↦ by
            have hle := MvPolynomial.le_totalDegree hu
            have h0_le : u 0 ≤ u.sum fun _ e ↦ e := by
              by_cases hu0_z : u 0 = 0
              · omega
              · exact Finset.single_le_sum (f := fun i ↦ u i) (fun _ _ ↦ Nat.zero_le _)
                  (Finsupp.mem_support_iff.mpr hu0_z)
            dsimp only [D] at hm_gt
            omega
        simp [sliceCoeff, hempty]
      · push Not at hm_gt
        let U : Polynomial F := ∑ k ∈ Finset.range (D + 1),
          Polynomial.C (MvPolynomial.eval x' (sliceCoeff k)) * Polynomial.X ^ k
        have hU_deg : U.natDegree ≤ D :=
          Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk ↦
            (Polynomial.natDegree_C_mul_X_pow_le _ k).trans
              (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
        have hU_eval (a : F) (ha : a ∈ S) : Polynomial.eval a U = 0 := by
          rw [← heval (Fin.cons a x') (Fin.cases ha hx')]
          dsimp only [U]
          rw [poly_eval_sum]
          simp_rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
            sliceCoeff, map_sum, Finset.sum_mul]
          have hinner (k : ℕ) :
              (∑ u ∈ R.support.filter (fun u ↦ u 0 = k),
                MvPolynomial.eval x'
                  (MvPolynomial.monomial (u.comapDomain Fin.succ (Fin.succ_injective n).injOn)
                    (R.coeff u)) * a ^ k) =
              ∑ u ∈ R.support.filter (fun u ↦ u 0 = k),
                MvPolynomial.eval x'
                  (MvPolynomial.monomial (u.comapDomain Fin.succ (Fin.succ_injective n).injOn)
                    (R.coeff u)) * a ^ (u 0) :=
            Finset.sum_congr rfl fun u hu ↦ by rw [(Finset.mem_filter.mp hu).2]
          simp_rw [hinner]
          rw [← Finset.sum_biUnion]
          · conv_rhs => rw [R.as_sum, map_sum]
            have hbiU : (Finset.range (D + 1)).biUnion
                (fun k ↦ R.support.filter (fun u ↦ u 0 = k)) = R.support := by
              ext u; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
              refine ⟨fun ⟨_, _, hu, _⟩ ↦ hu, fun hu ↦ ⟨u 0, ?_, hu, rfl⟩⟩
              have hle := MvPolynomial.le_totalDegree hu
              have h0_le : u 0 ≤ u.sum fun _ e ↦ e := by
                by_cases hz : u 0 = 0
                · omega
                · exact Finset.single_le_sum (f := fun i ↦ u i) (fun _ _ ↦ Nat.zero_le _)
                    (Finsupp.mem_support_iff.mpr hz)
              dsimp only [D]; omega
            rw [hbiU]
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial, mul_assoc]
            congr 1
            let u' := u.comapDomain Fin.succ (Fin.succ_injective n).injOn
            rw [Finsupp.prod_of_support_subset u' (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
              Finsupp.prod_of_support_subset u (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
              Fin.prod_univ_succ, Fin.cons_zero, mul_comm]
            congr 1
          · intro k₁ _ k₂ _ hne_k
            exact Finset.disjoint_left.mpr fun u hu₁ hu₂ ↦
              hne_k ((Finset.mem_filter.mp hu₁).2.symm.trans (Finset.mem_filter.mp hu₂).2)
        have hU_zero : U = 0 := by
          by_contra hU_ne
          have hsub : S ⊆ U.roots.toFinset := fun a ha ↦ by
            rw [Multiset.mem_toFinset, Polynomial.mem_roots hU_ne]
            exact hU_eval a ha
          have hcard := (Finset.card_le_card hsub).trans
            ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' U).trans hU_deg))
          dsimp only [D] at hcard
          omega
        have hcoeff : U.coeff m = MvPolynomial.eval x' (sliceCoeff m) := by
          dsimp only [U]
          rw [poly_coeff_sum, Finset.sum_eq_single m]
          · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_left rfl, mul_one]
          · intro k _ hkm
            rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right hkm.symm, mul_zero]
          · intro hnot
            exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hm_gt))).elim
        rw [← hcoeff, hU_zero, Polynomial.coeff_zero]
    have hslice_zero (m : ℕ) : sliceCoeff m = 0 :=
      eq_zero_of_eval_eq_zero_of_totalDegree_lt (hslice_deg m) (hslice_eval m)
    ext u
    by_cases huR : u ∈ R.support
    · have h0 := congrArg
        (fun Q ↦ Q.coeff (u.comapDomain Fin.succ (Fin.succ_injective n).injOn))
        (hslice_zero (u 0))
      dsimp only [sliceCoeff] at h0
      rw [MvPolynomial.coeff_sum, Finset.sum_eq_single u] at h0
      · simpa [MvPolynomial.coeff_monomial] using h0
      · intro v hv hvu
        have hv0 : v 0 = u 0 := (Finset.mem_filter.mp hv).2
        have hne_comap : v.comapDomain Fin.succ (Fin.succ_injective n).injOn ≠
            u.comapDomain Fin.succ (Fin.succ_injective n).injOn := fun heq ↦ hvu <| by
          ext i; refine Fin.cases hv0 (fun j ↦ ?_) i
          simpa [Finsupp.comapDomain_apply] using congrArg (· j) heq
        simp [MvPolynomial.coeff_monomial, hne_comap]
      · intro hnot
        exact (hnot (Finset.mem_filter.mpr ⟨huR, rfl⟩)).elim
    · simpa using MvPolynomial.notMem_support_iff.mp huR

/-- Two polynomials of total degree `< p` over `ZMod p` agreeing on `(ZMod p)^n` are equal. -/
theorem eq_of_agreesOn_univ_of_totalDegree_lt {p n : ℕ} [Fact p.Prime]
    {P Q : MvPolynomial (Fin n) (ZMod p)} (hP : P.totalDegree < p) (hQ : Q.totalDegree < p)
    (h : AgreesOn Finset.univ P Q) : P = Q := by
  have hsub_deg : (P - Q).totalDegree < (Finset.univ : Finset (ZMod p)).card := by
    rw [Finset.card_univ, ZMod.card]
    exact lt_of_le_of_lt (MvPolynomial.totalDegree_sub P Q) (max_lt hP hQ)
  have h0 := eq_zero_of_eval_eq_zero_of_totalDegree_lt hsub_deg fun x _ ↦ by
    rw [map_sub, agreesOn_iff.mp h x (fun _ ↦ Finset.mem_univ _), sub_self]
  exact sub_eq_zero.mp h0

/-- Quantitative rank bound $B_{p, d}(\varepsilon)$ for Theorem 1.1 (`Theorem of Green and Tao`,
`main.tex`, line 91). -/
noncomputable def greenTaoBound (p d : ℕ) [NeZero p] (ε : ℝ) : ℕ :=
  2 * polyEquidistBound (p := p) d Finset.univ ε

/-- **Theorem 1.1 (`Theorem of Green and Tao`, `main.tex`, line 91)**: for every prime $p \ge 2$,
integer $0 < d < p$, $\varepsilon > 0$, and degree-$d$ polynomial
$P : (\mathbb{Z}/p\mathbb{Z})^n \to \mathbb{Z}/p\mathbb{Z}$ satisfying
$|\mathbb{E}_{x \in (\mathbb{Z}/p\mathbb{Z})^n} \omega_p^{P(x)}| \ge \varepsilon$, there exist
$k \le B_{p, d}(\varepsilon)$, polynomials $P_1, \dots, P_k$ of total degree at most $d - 1$, and
$F : (\mathbb{Z}/p\mathbb{Z})^k \to \mathbb{Z}/p\mathbb{Z}$ such that
$P(x) = F(P_1(x), \dots, P_k(x))$ for all $x \in (\mathbb{Z}/p\mathbb{Z})^n$. -/
theorem green_tao_equidistribution {p n d : ℕ} [Fact p.Prime] (hd : 0 < d) (hdp : d < p)
    {ε : ℝ} (hε : 0 < ε) {P : MvPolynomial (Fin n) (ZMod p)} (hP : P.totalDegree = d)
    (hbias : ε ≤ ‖biasChar (ZMod.stdAddChar (N := p)) (fun x ↦ MvPolynomial.eval x P)‖) :
    ∃ (k : ℕ) (Ps : Fin k → MvPolynomial (Fin n) (ZMod p))
      (F : (Fin k → ZMod p) → ZMod p),
      k ≤ greenTaoBound p d ε ∧
        (∀ j : Fin k, (Ps j).totalDegree ≤ d - 1) ∧
        ∀ x : Fin n → ZMod p, MvPolynomial.eval x P = F (fun j ↦ MvPolynomial.eval x (Ps j)) := by
  have hchar_eq : ZMod.stdAddChar (N := p) = charOf p 1 := by
    ext x; simp [charOf_apply]
  rw [biasChar_def, hchar_eq] at hbias
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hd) with hd1 | hd2
  · subst hd1
    have h0 : biasCharSet (charOf p 1) Finset.univ (fun x ↦ MvPolynomial.eval x P) = 0 := by
      rw [biasCharSet_def, ← biasSet_def]
      exact biasSet_univ_degree_one_eq_zero one_ne_zero hP
    rw [h0, norm_zero] at hbias
    linarith
  · have hSne : (Finset.univ : Finset (ZMod p)).Nonempty := Finset.univ_nonempty
    have hχ : charOf p 1 ≠ 1 := charOf_ne_one_of_ne_zero one_ne_zero
    have hm := (main_theorem (by omega) hdp hSne hε hP hχ hbias).2
    obtain ⟨Q, hQ_deg, hPQ, hQ_rk⟩ := exists_polyRankDegOn Finset.univ hP.le
    have hQP : Q = P := (eq_of_agreesOn_univ_of_totalDegree_lt (hP.trans_lt hdp)
      (lt_of_le_of_lt hQ_deg hdp) hPQ).symm
    subst hQP
    set r := polyRankDeg d Q
    obtain ⟨Q_f, R_f, hQ_lt, hR_lt, _, hQ_sum⟩ :=
      (hasPolyRankDegLe_iff_of_two_le hd2 r Q).mp (hasPolyRankDegLe_polyRankDeg hP.le)
    refine ⟨2 * r, fun j ↦ if hj : j.1 < r then Q_f ⟨j.1, hj⟩ else R_f ⟨j.1 - r, by omega⟩,
      fun z ↦ ∑ i : Fin r, z ⟨i.1, by omega⟩ * z ⟨i.1 + r, by omega⟩,
      by dsimp only [greenTaoBound, r]; omega, fun j ↦ ?_, fun x ↦ ?_⟩
    · dsimp only
      split_ifs with hj
      · exact Nat.le_sub_one_of_lt (hQ_lt ⟨j.1, hj⟩)
      · exact Nat.le_sub_one_of_lt (hR_lt ⟨j.1 - r, by omega⟩)
    · conv_lhs => rw [hQ_sum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h1 : i.1 < r := i.isLt
      have h2 : ¬ (i.1 + r < r) := by omega
      have hsub : i.1 + r - r = i.1 := by omega
      simp [h1, h2, hsub, map_mul]

/-- Exact algebraic sum-of-products refinement (`main.tex`, line 99): for $2 \le d < p$, $P$ equals
$\sum_{i=1}^r Q_i R_i$ as an exact `MvPolynomial` identity with
$r \le H_{p, d, \mathbb{F}_p}(\varepsilon)$ and $\deg Q_i, \deg R_i \le d - 1$. -/
theorem green_tao_poly_sum_mul {p n d : ℕ} [Fact p.Prime] (hd : 2 ≤ d) (hdp : d < p)
    {ε : ℝ} (hε : 0 < ε) {P : MvPolynomial (Fin n) (ZMod p)} (hP : P.totalDegree = d)
    (hbias : ε ≤ ‖biasChar (ZMod.stdAddChar (N := p)) (fun x ↦ MvPolynomial.eval x P)‖) :
    ∃ (r : ℕ) (Q R : Fin r → MvPolynomial (Fin n) (ZMod p)),
      r ≤ polyEquidistBound (p := p) d Finset.univ ε ∧
        (∀ i : Fin r, (Q i).totalDegree ≤ d - 1) ∧
        (∀ i : Fin r, (R i).totalDegree ≤ d - 1) ∧
        P = ∑ i : Fin r, Q i * R i := by
  have hchar_eq : ZMod.stdAddChar (N := p) = charOf p 1 := by
    ext x; simp [charOf_apply]
  rw [biasChar_def, hchar_eq] at hbias
  have hm := (main_theorem (by omega) hdp Finset.univ_nonempty hε hP
    (charOf_ne_one_of_ne_zero one_ne_zero) hbias).2
  obtain ⟨W, hW_deg, hPW, hW_rk⟩ := exists_polyRankDegOn Finset.univ hP.le
  have hWP : W = P :=
    (eq_of_agreesOn_univ_of_totalDegree_lt (hP.trans_lt hdp)
      (lt_of_le_of_lt hW_deg hdp) hPW).symm
  subst hWP
  obtain ⟨Q, R, hQ_lt, hR_lt, _, hP_sum⟩ :=
    (hasPolyRankDegLe_iff_of_two_le hd (polyRankDeg d W) W).mp
      (hasPolyRankDegLe_polyRankDeg hP.le)
  exact ⟨polyRankDeg d W, Q, R, hW_rk.trans_le hm,
    fun i ↦ Nat.le_sub_one_of_lt (hQ_lt i),
    fun i ↦ Nat.le_sub_one_of_lt (hR_lt i), hP_sum⟩

end GreenTao

end Papers.arxiv_2209_04932
