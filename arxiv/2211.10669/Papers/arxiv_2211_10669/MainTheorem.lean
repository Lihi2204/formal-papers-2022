module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sagar Shrivastava, "Littlewood-Richardson
   coefficients as a signed sum of Kostka numbers", arXiv:2211.10669,
   https://arxiv.org/abs/2211.10669. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Young.DominanceKostka
public import PaperLib.RepresentationTheory.Symmetric.LittlewoodRichardson
public import Papers.arxiv_2211_10669.Defs
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Basis
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Cauchy
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.HsymmPart

/-!
# Main Theorem, Corollary 1, and Worked Example (`arXiv:2211.10669`, §3)

This module formalizes Section 3 of Sagar Shrivastava, *"Littlewood-Richardson coefficients as a
signed sum of Kostka numbers"* (`arXiv:2211.10669`):

1. **Cauchy–determinant multilinearity expansion** (`cauchy_alternant_expansion`):
   combining Cauchy's identity with the bialternant formula for Schur polynomials and expanding
   the resulting determinant of formal power series in homogeneous degree `b`.
2. **Main Theorem** (`main_theorem_schur_mul`):
   $$S_\lambda S_\mu = \sum_{\xi \trianglelefteq \mu} K_{\mu \xi}
     \sum_{\sigma \in S_N / G(\xi)} (-1)^\eta S_{\eta(\lambda + \sigma(\xi) + \rho) - \rho}.$$
3. **Corollary 1** (`corollary1_lrCoeff_eq_signed_sum_kostka` and
   `corollary1_lrCoeff_eq_sum_coeff_schurPoly`):
   $$c_{\lambda \mu}^\nu = \sum_{\eta \in S_N,\; \psi \trianglelefteq \mu} (-1)^\eta K_{\mu \psi},$$
   where $\psi$ is the dominant rearrangement of $\eta(\nu + \rho) - (\lambda + \rho)$.
4. **Worked example** (`littlewoodRichardsonCoeff_532_433_965`):
   for $\lambda = (5, 3, 2)$, $\mu = (4, 3, 3)$, and $\nu = (9, 6, 5)$, $c_{\lambda \mu}^\nu = 1$.

All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2211_10669.cauchy_alternant_expansion`
- `Papers.arxiv_2211_10669.main_theorem_schur_mul`
- `Papers.arxiv_2211_10669.shiftedDiff`
- `Papers.arxiv_2211_10669.shiftedDiffNonneg`
- `Papers.arxiv_2211_10669.sortedDiffPartition`
- `Papers.arxiv_2211_10669.corollary1_lrCoeff_eq_signed_sum_kostka`
- `Papers.arxiv_2211_10669.corollary1_lrCoeff_eq_sum_coeff_schurPoly`
- `Papers.arxiv_2211_10669.partition965`
- `Papers.arxiv_2211_10669.littlewoodRichardsonCoeff_532_433_965`
-/

public section

namespace Papers.arxiv_2211_10669

open Finset MvPolynomial TauCeti YoungDiagram

/-- Constructive decidability of membership in `tupleStabilizer ξ` for tuples with decidable
equality, scoped to `Papers.arxiv_2211_10669`. -/
scoped instance instDecidableMemTupleStabilizer {N : ℕ} {α : Type*} [DecidableEq α]
    (ξ : Fin N → α) (σ : Equiv.Perm (Fin N)) : Decidable (σ ∈ tupleStabilizer ξ) :=
  decidable_of_iff (permActTuple σ ξ = ξ) mem_tupleStabilizer_iff.symm

/-- Constructive decidability of the dominance order on partitions of `n`, scoped to
`Papers.arxiv_2211_10669`. -/
scoped instance instDecidablePartitionDominates {n : ℕ} (μ ν : n.Partition) :
    Decidable (μ.Dominates ν) :=
  decidable_of_iff
    (∀ k : Fin (max μ.parts.card ν.parts.card + 1),
      ((ν.parts.sort (· ≥ ·)).take k).sum ≤ ((μ.parts.sort (· ≥ ·)).take k).sum)
    (by
      rw [Nat.Partition.dominates_iff]
      constructor
      · intro h k
        by_cases hk : k ≤ max μ.parts.card ν.parts.card
        · exact h ⟨k, Nat.lt_succ_of_le hk⟩
        · have hlt : max μ.parts.card ν.parts.card < k := Nat.lt_of_not_le hk
          have hlen_mu : (μ.parts.sort (· ≥ ·)).length ≤ k := by
            rw [Multiset.length_sort]; omega
          have hlen_nu : (ν.parts.sort (· ≥ ·)).length ≤ k := by
            rw [Multiset.length_sort]; omega
          rw [List.take_of_length_le hlen_nu, List.take_of_length_le hlen_mu]
          have hsum_nu : (ν.parts.sort (· ≥ ·)).sum = n := by
            rw [← Multiset.sum_coe, Multiset.sort_eq, ν.parts_sum]
          have hsum_mu : (μ.parts.sort (· ≥ ·)).sum = n := by
            rw [← Multiset.sum_coe, Multiset.sort_eq, μ.parts_sum]
          omega
      · intro h k; exact h k)

/-! ### Private auxiliary lemmas for power series, partitions, and Schur polynomials -/

private theorem schurPoly_fin_eq_diagramSchurPoly (N : ℕ) (R : Type*) [CommSemiring R]
    {a : ℕ} (lam : a.Partition) :
    schurPoly (Fin N) R lam = diagramSchurPoly N R (ofPartition lam) := by
  rw [schurPoly_eq_rename, rename_diagramSchurPoly]

private theorem map_signedWeylSchur {N : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (β : Fin N → ℕ) :
    MvPolynomial.map f (signedWeylSchur N R β) = signedWeylSchur N S β := by
  by_cases hβ : Function.Injective β
  · rw [signedWeylSchur_of_injective hβ, signedWeylSchur_of_injective hβ,
      Units.smul_def, Units.smul_def, map_zsmul, map_diagramSchurPoly]
  · rw [signedWeylSchur_of_not_injective hβ, signedWeylSchur_of_not_injective hβ, map_zero]

private theorem powerSeries_coeff_prod {ι S : Type*} [DecidableEq ι] [CommSemiring S]
    (s : Finset ι) (f : ι → PowerSeries S) (b : ℕ) :
    PowerSeries.coeff b (∏ i ∈ s, f i) =
      ∑ k ∈ Finset.piAntidiag s b, ∏ i ∈ s, PowerSeries.coeff (k i) (f i) := by
  classical
  induction s using Finset.induction_on generalizing b with
  | empty =>
    rw [Finset.prod_empty, Finset.piAntidiag_empty]
    by_cases hb : b = 0
    · subst hb; simp
    · simp [hb, PowerSeries.coeff_one]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, PowerSeries.coeff_mul, Finset.piAntidiag_insert ha,
      Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun p _ => ?_
      rw [ih p.2, Finset.mul_sum, Finset.sum_image]
      · refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.prod_insert ha]
        have hka : k a = 0 := by
          by_contra hne; exact ha ((Finset.mem_piAntidiag.mp hk).2 a hne)
        simp only [hka, ↓reduceIte, zero_add]
        congr 1
        refine Finset.prod_congr rfl fun i hi => ?_
        have hne : i ≠ a := fun h => ha (h ▸ hi)
        simp [hne]
      · intro k₁ hk₁ k₂ hk₂ hEq
        funext j
        have hj := congrFun hEq j
        by_cases hja : j = a
        · subst hja
          have h1 : k₁ j = 0 := by
            by_contra hne; exact ha ((Finset.mem_piAntidiag.mp hk₁).2 j hne)
          have h2 : k₂ j = 0 := by
            by_contra hne; exact ha ((Finset.mem_piAntidiag.mp hk₂).2 j hne)
          rw [h1, h2]
        · simpa [hja] using hj
    · intro x hx y hy hxy
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro g hgx hgy
      simp only [Finset.mem_image] at hgx hgy
      rcases hgx with ⟨kx, hkx, rfl⟩
      rcases hgy with ⟨ky, hky, hEq⟩
      have hkx_a : kx a = 0 := by
        by_contra hne; exact ha ((Finset.mem_piAntidiag.mp hkx).2 a hne)
      have hky_a : ky a = 0 := by
        by_contra hne; exact ha ((Finset.mem_piAntidiag.mp hky).2 a hne)
      have ha_eq : x.1 = y.1 := by
        have := congrFun hEq a
        simpa [hkx_a, hky_a] using this.symm
      have hsum_x : x.1 + x.2 = b := Finset.mem_antidiagonal.mp hx
      have hsum_y : y.1 + y.2 = b := Finset.mem_antidiagonal.mp hy
      exact hxy (Prod.ext ha_eq (by omega))

private theorem powerSeries_coeff_units_smul {S : Type*} [CommRing S] (u : ℤˣ)
    (f : PowerSeries S) (b : ℕ) :
    PowerSeries.coeff b (u • f) = u • PowerSeries.coeff b f := by
  rw [Units.smul_def, Units.smul_def, map_zsmul]

private theorem aeval_hsymm_outer_inner (N : ℕ) (R : Type*) [CommRing R] (i : Fin N) (r : ℕ) :
    aeval (fun j : Fin N =>
        (X i : MvPolynomial (Fin N) (MvPolynomial (Fin N) R)) * C (X j))
      (hsymm (Fin N) R r) =
      C (hsymm (Fin N) R r) * (X i : MvPolynomial (Fin N) (MvPolynomial (Fin N) R)) ^ r := by
  rw [hsymm_eq_sum_piAntidiag R r, map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun γ hγ => ?_
  have hsum : ∑ j : Fin N, γ j = r := (Finset.mem_piAntidiag.mp hγ).1
  rw [map_prod, map_prod]
  simp only [map_pow, aeval_X, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hsum,
    mul_comm]

private theorem aeval_X_schurPoly (N : ℕ) (R : Type*) [CommRing R] {d : ℕ} (mu : d.Partition) :
    aeval (fun i : Fin N => (X i : MvPolynomial (Fin N) (MvPolynomial (Fin N) R)))
      (schurPoly (Fin N) R mu) =
      schurPoly (Fin N) (MvPolynomial (Fin N) R) mu := by
  have h : (aeval (fun i : Fin N => (X i : MvPolynomial (Fin N) (MvPolynomial (Fin N) R))) :
      MvPolynomial (Fin N) R →ₐ[R] MvPolynomial (Fin N) (MvPolynomial (Fin N) R)).toRingHom =
      MvPolynomial.map (C : R →+* MvPolynomial (Fin N) R) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [MvPolynomial.algebraMap_eq]
    · intro i; simp
  change (aeval (fun i : Fin N => (X i : MvPolynomial (Fin N) (MvPolynomial (Fin N) R)))).toRingHom
    (schurPoly (Fin N) R mu) = _
  rw [h, map_schurPoly]

private theorem aeval_CX_schurPoly (N : ℕ) (R : Type*) [CommRing R] {d : ℕ} (mu : d.Partition) :
    aeval (fun j : Fin N => (C (X j) : MvPolynomial (Fin N) (MvPolynomial (Fin N) R)))
      (schurPoly (Fin N) R mu) =
      C (schurPoly (Fin N) R mu) := by
  have h : (aeval (fun j : Fin N => (C (X j) : MvPolynomial (Fin N) (MvPolynomial (Fin N) R))) :
      MvPolynomial (Fin N) R →ₐ[R] MvPolynomial (Fin N) (MvPolynomial (Fin N) R)).toRingHom =
      (C : MvPolynomial (Fin N) R →+* MvPolynomial (Fin N) (MvPolynomial (Fin N) R)) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [MvPolynomial.algebraMap_eq]
    · intro j; simp
  exact RingHom.congr_fun h (schurPoly (Fin N) R mu)

private theorem map_univ_val_perm {α : Type*} [Fintype α] (e : Equiv.Perm α) :
    Finset.univ.val.map e = Finset.univ.val := by
  have h : Finset.univ.map e.toEmbedding = (Finset.univ : Finset α) := by
    ext x
    simp only [Finset.mem_map, Finset.mem_univ, Equiv.coe_toEmbedding, true_and, iff_true]
    exact ⟨e.symm x, e.apply_symm_apply x⟩
  exact congrArg Finset.val h

private theorem univ_val_fin_eq (N : ℕ) :
    (Finset.univ : Finset (Fin N)).val = (List.finRange N : Multiset (Fin N)) := by
  have h : (⟨List.finRange N, List.nodup_finRange N⟩ : Finset (Fin N)) = Finset.univ := by
    ext x
    simp only [Finset.mem_univ, iff_true]
    exact List.mem_finRange x
  exact congrArg Finset.val h.symm

private theorem map_val_univ_fin (N : ℕ) :
    (Finset.univ : Finset (Fin N)).val.map Fin.val = (Finset.range N).val := by
  have h : (Finset.univ : Finset (Fin N)).map ⟨Fin.val, Fin.val_injective⟩ = Finset.range N := by
    ext i
    simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and,
      Finset.mem_range]
    exact ⟨fun ⟨j, hj⟩ => hj ▸ j.isLt, fun hi => ⟨⟨i, hi⟩, rfl⟩⟩
  exact congrArg Finset.val h

private theorem antitone_eq_of_comp_perm {N : ℕ} {f g : Fin N → ℕ} (hf : Antitone f)
    (hg : Antitone g) (e : Equiv.Perm (Fin N)) (h : f ∘ e = g) : f = g := by
  have hperm : List.Perm (List.ofFn f) (List.ofFn g) := by
    rw [← Multiset.coe_eq_coe]
    have h1 : (List.ofFn f : Multiset ℕ) = Finset.univ.val.map f := by
      rw [List.ofFn_eq_map, univ_val_fin_eq]; rfl
    have h2 : (List.ofFn g : Multiset ℕ) = Finset.univ.val.map g := by
      rw [List.ofFn_eq_map, univ_val_fin_eq]; rfl
    rw [h1, h2, ← h, ← Multiset.map_map, map_univ_val_perm]
  have hsort_f : (List.ofFn f).Pairwise (· ≥ ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.getElem_ofFn]
    exact hf (Fin.mk_le_mk.mpr (le_of_lt hij))
  have hsort_g : (List.ofFn g).Pairwise (· ≥ ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.getElem_ofFn]
    exact hg (Fin.mk_le_mk.mpr (le_of_lt hij))
  have hlist : List.ofFn f = List.ofFn g :=
    List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h2 h1) hsort_f hsort_g hperm
  funext i
  have := congrArg (fun l => l.getD (i : ℕ) 0) hlist
  simpa [List.getD_eq_getElem?_getD] using this

private def tupleToPartition {N b : ℕ} (k : Fin N → ℕ) (hk : ∑ j : Fin N, k j = b) :
    b.Partition :=
  (YoungDiagram.ofRowLensFin (k ∘ Tuple.sortDesc k) (Tuple.antitone_sortDesc k)).toPartition
    (by
      rw [YoungDiagram.card_ofRowLensFin]
      exact (Equiv.sum_comp (Tuple.sortDesc k) k).trans hk)

private theorem ofPartition_tupleToPartition {N b : ℕ} (k : Fin N → ℕ)
    (hk : ∑ j : Fin N, k j = b) :
    ofPartition (tupleToPartition k hk) =
      YoungDiagram.ofRowLensFin (k ∘ Tuple.sortDesc k) (Tuple.antitone_sortDesc k) :=
  YoungDiagram.ofPartition_toPartition _

private theorem rowLen_ofPartition_tupleToPartition {N b : ℕ} (k : Fin N → ℕ)
    (hk : ∑ j : Fin N, k j = b) (i : Fin N) :
    (ofPartition (tupleToPartition k hk)).rowLen i = k (Tuple.sortDesc k i) := by
  rw [ofPartition_tupleToPartition, YoungDiagram.rowLen_ofRowLensFin]; rfl

private theorem colLen_zero_ofPartition_tupleToPartition_le {N b : ℕ} (k : Fin N → ℕ)
    (hk : ∑ j : Fin N, k j = b) :
    (ofPartition (tupleToPartition k hk)).colLen 0 ≤ N := by
  rw [ofPartition_tupleToPartition]; exact YoungDiagram.colLen_zero_ofRowLensFin_le _ _

private theorem card_ofPartition {n : ℕ} (p : n.Partition) : (ofPartition p).card = n := by
  rw [YoungDiagram.card_eq_sum_range_rowLen (ofPartition p) le_rfl]
  have h1 := YoungDiagram.sum_map_coe_rowLens (ofPartition p) id
  simp only [id_eq, Multiset.map_id'] at h1
  rw [← h1]
  have h2 : ((ofPartition p).rowLens : Multiset ℕ) = p.parts := by
    rw [YoungDiagram.rowLens_ofPartition_eq_sort_parts, Multiset.sort_eq]
  rw [h2, p.parts_sum]

private theorem sum_rowLen_fin_ofPartition {N b : ℕ} (ξ : b.Partition)
    (hξ : (ofPartition ξ).colLen 0 ≤ N) :
    ∑ j : Fin N, (ofPartition ξ).rowLen j = b := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (ofPartition ξ).rowLen i) N,
    ← YoungDiagram.card_eq_sum_range_rowLen (ofPartition ξ) hξ, card_ofPartition]

private theorem prod_hsymm_rowLen_eq_hsymmPart (N : ℕ) (R : Type*) [CommSemiring R]
    {b : ℕ} (ξ : b.Partition) (hξ : (ofPartition ξ).colLen 0 ≤ N) :
    ∏ j : Fin N, hsymm (Fin N) R ((ofPartition ξ).rowLen j) = hsymmPart (Fin N) R ξ := by
  rw [Fin.prod_univ_eq_prod_range (fun i => hsymm (Fin N) R ((ofPartition ξ).rowLen i)) N]
  have hsplit :
      ∏ i ∈ Finset.range N, hsymm (Fin N) R ((ofPartition ξ).rowLen i) =
        ∏ i ∈ Finset.range ((ofPartition ξ).colLen 0),
          hsymm (Fin N) R ((ofPartition ξ).rowLen i) := by
    refine (Finset.prod_subset (Finset.range_mono hξ) ?_).symm
    intro i _ hnot
    simp only [Finset.mem_range, not_lt] at hnot
    rw [YoungDiagram.rowLen_eq_zero_of_colLen_le hnot, hsymm_zero]
  rw [hsplit]
  have hparts : ((ofPartition ξ).rowLens : Multiset ℕ) = ξ.parts := by
    rw [YoungDiagram.rowLens_ofPartition_eq_sort_parts, Multiset.sort_eq]
  rw [hsymmPart, ← hparts, YoungDiagram.coe_rowLens, Multiset.map_map]
  rfl

private theorem prod_hsymm_cosetActTuple (N : ℕ) (R : Type*) [CommSemiring R]
    {b : ℕ} (ξ : b.Partition) (hξ : (ofPartition ξ).colLen 0 ≤ N)
    (q : Equiv.Perm (Fin N) ⧸ tupleStabilizer (fun j : Fin N => (ofPartition ξ).rowLen j)) :
    ∏ j : Fin N,
        hsymm (Fin N) R (cosetActTuple (fun j : Fin N => (ofPartition ξ).rowLen j) q j) =
      hsymmPart (Fin N) R ξ := by
  induction q using Quotient.inductionOn' with | h σ =>
  simp only [cosetActTuple_mk, permActTuple_apply]
  rw [Equiv.prod_comp σ.symm (fun j : Fin N => hsymm (Fin N) R ((ofPartition ξ).rowLen j))]
  exact prod_hsymm_rowLen_eq_hsymmPart N R ξ hξ

/-! ### Part 1: Cauchy–determinant expansion and Main Theorem -/

/-- Expanding the product of a Schur polynomial with Cauchy's identity via the bialternant
formula and column multilinearity of the determinant yields a sum of alternants over all
non-negative integer exponent tuples summing to `b`. -/
theorem cauchy_alternant_expansion (N : ℕ) (R : Type*) [CommRing R]
    {a b : ℕ} (lam : a.Partition) (hlam : (ofPartition lam).colLen 0 ≤ N) :
    ∑ mu : b.Partition,
        MvPolynomial.C (schurPoly (Fin N) R mu) *
          (schurPoly (Fin N) (MvPolynomial (Fin N) R) lam *
            schurPoly (Fin N) (MvPolynomial (Fin N) R) mu *
            alternant (Fin N) (MvPolynomial (Fin N) R) (staircaseVec N)) =
      ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin N)) b,
        MvPolynomial.C (∏ j : Fin N, hsymm (Fin N) R (k j)) *
          alternant (Fin N) (MvPolynomial (Fin N) R)
            (shiftedTuple N (ofPartition lam) k) := by
  let S := MvPolynomial (Fin N) (MvPolynomial (Fin N) R)
  let F : Fin N → PowerSeries S := fun i =>
    ∏ j : Fin N, PowerSeries.mk (fun m => ((X i : S) * C (X j)) ^ m)
  have hF_eq : ∀ i : Fin N,
      F i = PowerSeries.mk (fun r => C (hsymm (Fin N) R r) * (X i : S) ^ r) := by
    intro i
    dsimp only [F]
    rw [← mk_aeval_hsymm_eq_prod_mk_pow (R := R) (S := S)
      (fun j : Fin N => (X i : S) * C (X j))]
    congr 1; funext r; exact aeval_hsymm_outer_inner N R i r
  have hF_coeff : ∀ (i : Fin N) (r : ℕ),
      PowerSeries.coeff r (F i) = C (hsymm (Fin N) R r) * (X i : S) ^ r := by
    intro i r; rw [hF_eq i, PowerSeries.coeff_mk]
  have hprod_F :
      ∏ i : Fin N, F i =
        PowerSeries.mk (fun d => ∑ mu : d.Partition,
          C (schurPoly (Fin N) R mu) * schurPoly (Fin N) (MvPolynomial (Fin N) R) mu) := by
    have hc := cauchy_identity_powerSeries (R := R) (S := S) N
      (fun i : Fin N => (X i : S)) (fun j : Fin N => (C (X j) : S))
    dsimp only [F]
    rw [← hc]
    congr 1; funext d
    refine Finset.sum_congr rfl fun mu _ => ?_
    rw [aeval_X_schurPoly, aeval_CX_schurPoly, mul_comm]
  let M : Matrix (Fin N) (Fin N) (PowerSeries S) :=
    Matrix.of fun i j => PowerSeries.C ((X i : S) ^ ((ofPartition lam).betaNumber N j)) * F i
  have hdet_lhs :
      M.det =
        (∏ i : Fin N, F i) *
          PowerSeries.C
            (alternant (Fin N) (MvPolynomial (Fin N) R)
              (fun j : Fin N => (ofPartition lam).betaNumber N j)) := by
    rw [Matrix.det_apply', alternant_eq_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [M, Matrix.of_apply, Finset.prod_mul_distrib, Units.smul_def, zsmul_eq_mul,
      map_mul, map_intCast, ← map_prod]
    rw [Equiv.prod_comp σ F]
    ring
  have hcoeff_lhs :
      PowerSeries.coeff b M.det =
        ∑ mu : b.Partition,
          C (schurPoly (Fin N) R mu) *
            (schurPoly (Fin N) (MvPolynomial (Fin N) R) lam *
              schurPoly (Fin N) (MvPolynomial (Fin N) R) mu *
              alternant (Fin N) (MvPolynomial (Fin N) R) (staircaseVec N)) := by
    rw [hdet_lhs, hprod_F, PowerSeries.coeff_mul_C, PowerSeries.coeff_mk, Finset.sum_mul]
    have hbialt :
        alternant (Fin N) (MvPolynomial (Fin N) R)
            (fun j : Fin N => (ofPartition lam).betaNumber N j) =
          schurPoly (Fin N) (MvPolynomial (Fin N) R) lam *
            alternant (Fin N) (MvPolynomial (Fin N) R) (staircaseVec N) := by
      rw [schurPoly_fin_eq_diagramSchurPoly, schur_bialternant_identity N _ (ofPartition lam) hlam]
      congr 1; funext j; rw [betaNumber_eq_rowLen_add_staircaseVec]
    rw [hbialt]
    refine Finset.sum_congr rfl fun _ _ => by ring
  have hcoeff_rhs :
      PowerSeries.coeff b M.det =
        ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin N)) b,
          C (∏ j : Fin N, hsymm (Fin N) R (k j)) *
            alternant (Fin N) (MvPolynomial (Fin N) R)
              (shiftedTuple N (ofPartition lam) k) := by
    rw [Matrix.det_apply', map_sum]
    calc
      ∑ σ : Equiv.Perm (Fin N),
          PowerSeries.coeff b
            (((Equiv.Perm.sign σ : ℤ) : PowerSeries S) * ∏ j : Fin N, M (σ j) j)
        = ∑ σ : Equiv.Perm (Fin N),
            Equiv.Perm.sign σ •
              ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin N)) b,
                ∏ j : Fin N, PowerSeries.coeff (k j) (M (σ j) j) := by
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [← zsmul_eq_mul, ← Units.smul_def, powerSeries_coeff_units_smul,
            powerSeries_coeff_prod]
      _ = ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin N)) b,
            ∑ σ : Equiv.Perm (Fin N),
              Equiv.Perm.sign σ • ∏ j : Fin N, PowerSeries.coeff (k j) (M (σ j) j) := by
          simp_rw [Finset.smul_sum]; exact Finset.sum_comm
      _ = ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin N)) b,
            C (∏ j : Fin N, hsymm (Fin N) R (k j)) *
              alternant (Fin N) (MvPolynomial (Fin N) R)
                (shiftedTuple N (ofPartition lam) k) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [alternant_eq_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [mul_smul_comm]
          congr 1
          have hterm : ∀ j : Fin N,
              PowerSeries.coeff (k j) (M (σ j) j) =
                C (hsymm (Fin N) R (k j)) *
                  (X (σ j) : S) ^ (shiftedTuple N (ofPartition lam) k j) := by
            intro j
            simp only [M, Matrix.of_apply, PowerSeries.coeff_C_mul, hF_coeff]
            rw [shiftedTuple_eq_betaNumber_add, pow_add]; ring
          simp_rw [hterm, Finset.prod_mul_distrib, map_prod]
  exact hcoeff_lhs.symm.trans hcoeff_rhs

private theorem sum_piAntidiag_eq_sum_partition_coset {N b : ℕ} {M : Type*} [AddCommMonoid M]
    (F : (Fin N → ℕ) → M) :
    ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin N)) b, F k =
      ∑ ξ ∈ Finset.univ.filter (fun ξ : b.Partition => (ofPartition ξ).colLen 0 ≤ N),
        ∑ q : Equiv.Perm (Fin N) ⧸
            tupleStabilizer (fun j : Fin N => (ofPartition ξ).rowLen j),
          F (cosetActTuple (fun j : Fin N => (ofPartition ξ).rowLen j) q) := by
  let S_idx :=
    Σ (ξ : {ξ : b.Partition // (ofPartition ξ).colLen 0 ≤ N}),
      Equiv.Perm (Fin N) ⧸ tupleStabilizer (fun j : Fin N => (ofPartition ξ.1).rowLen j)
  have hsigma :
      ∑ ξ ∈ Finset.univ.filter (fun ξ : b.Partition => (ofPartition ξ).colLen 0 ≤ N),
          ∑ q : Equiv.Perm (Fin N) ⧸
              tupleStabilizer (fun j : Fin N => (ofPartition ξ).rowLen j),
            F (cosetActTuple (fun j : Fin N => (ofPartition ξ).rowLen j) q) =
        ∑ p : S_idx,
          F (cosetActTuple (fun j : Fin N => (ofPartition p.1.1).rowLen j) p.2) := by
    rw [Fintype.sum_sigma, Finset.sum_subtype (Finset.univ.filter _)
      (p := fun ξ : b.Partition => (ofPartition ξ).colLen 0 ≤ N)
      (fun x => by simp only [Finset.mem_filter, Finset.mem_univ, true_and])]
  rw [hsigma]
  symm
  refine Finset.sum_bij
    (fun (p : S_idx) _ =>
      cosetActTuple (fun j : Fin N => (ofPartition p.1.1).rowLen j) p.2)
    ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨⟨ξ, hξ⟩, q⟩ _
    rw [Finset.mem_piAntidiag]
    refine ⟨?_, fun i _ => Finset.mem_univ i⟩
    induction q using Quotient.inductionOn' with | h σ =>
    simp only [cosetActTuple_mk, permActTuple_apply]
    rw [Equiv.sum_comp σ.symm (fun j : Fin N => (ofPartition ξ).rowLen j)]
    exact sum_rowLen_fin_ofPartition ξ hξ
  · rintro ⟨⟨ξ₁, hξ₁⟩, q₁⟩ _ ⟨⟨ξ₂, hξ₂⟩, q₂⟩ _ hEq
    have hξ_eq : ξ₁ = ξ₂ := by
      induction q₁ using Quotient.inductionOn' with | h σ₁ =>
      induction q₂ using Quotient.inductionOn' with | h σ₂ =>
      simp only [cosetActTuple_mk] at hEq
      have hcomp :
          (fun j : Fin N => (ofPartition ξ₁).rowLen j) ∘ (σ₁.symm * σ₂) =
            (fun j : Fin N => (ofPartition ξ₂).rowLen j) := by
        funext j
        have := congrFun hEq (σ₂ j)
        simpa [permActTuple_apply, Equiv.Perm.mul_apply] using this
      have hrow := antitone_eq_of_comp_perm
        (fun _ _ hij => (ofPartition ξ₁).rowLen_anti _ _ hij)
        (fun _ _ hij => (ofPartition ξ₂).rowLen_anti _ _ hij) (σ₁.symm * σ₂) hcomp
      apply YoungDiagram.ofPartition_injective
      rw [← YoungDiagram.ofRowLensFin_rowLen (ofPartition ξ₁) hξ₁,
        ← YoungDiagram.ofRowLensFin_rowLen (ofPartition ξ₂) hξ₂]
      congr 1
    subst hξ_eq
    have hq_eq : q₁ = q₂ := cosetActTuple_injective _ hEq
    subst hq_eq; rfl
  · intro k hk
    have hsum : ∑ j : Fin N, k j = b := (Finset.mem_piAntidiag.mp hk).1
    let ξ : b.Partition := tupleToPartition k hsum
    have hξ : (ofPartition ξ).colLen 0 ≤ N := colLen_zero_ofPartition_tupleToPartition_le k hsum
    refine ⟨⟨⟨ξ, hξ⟩, (Tuple.sortDesc k : Equiv.Perm (Fin N) ⧸
      tupleStabilizer (fun j : Fin N => (ofPartition ξ).rowLen j))⟩, Finset.mem_univ _, ?_⟩
    funext j
    simp only [cosetActTuple_mk, permActTuple_apply]
    rw [rowLen_ofPartition_tupleToPartition k hsum]
    simp

private theorem main_theorem_schur_mul_int (N : ℕ) {a b : ℕ}
    (lam : a.Partition) (mu : b.Partition)
    (hlam : (ofPartition lam).colLen 0 ≤ N)
    (hmu : (ofPartition mu).colLen 0 ≤ N) :
    schurPoly (Fin N) ℤ lam * schurPoly (Fin N) ℤ mu =
      ∑ ξ ∈ Finset.univ.filter (fun ξ : b.Partition =>
          mu.Dominates ξ ∧ (ofPartition ξ).colLen 0 ≤ N),
        (kostkaNumber mu ξ : ℤ) •
          ∑ q : Equiv.Perm (Fin N) ⧸
              tupleStabilizer (fun j : Fin N => (ofPartition ξ).rowLen j),
            signedWeylSchur N ℤ
              (shiftedTuple N (ofPartition lam)
                (cosetActTuple (fun j : Fin N => (ofPartition ξ).rowLen j) q)) := by
  have hexp := cauchy_alternant_expansion N ℤ (b := b) lam hlam
  rw [sum_piAntidiag_eq_sum_partition_coset] at hexp
  have hcancel :
      ∑ γ : b.Partition,
          MvPolynomial.C (schurPoly (Fin N) ℤ γ) *
            (schurPoly (Fin N) (MvPolynomial (Fin N) ℤ) lam *
              schurPoly (Fin N) (MvPolynomial (Fin N) ℤ) γ) =
        ∑ ξ ∈ Finset.univ.filter (fun ξ : b.Partition => (ofPartition ξ).colLen 0 ≤ N),
          MvPolynomial.C (hsymmPart (Fin N) ℤ ξ) *
            ∑ q : Equiv.Perm (Fin N) ⧸
                tupleStabilizer (fun j : Fin N => (ofPartition ξ).rowLen j),
              signedWeylSchur N (MvPolynomial (Fin N) ℤ)
                (shiftedTuple N (ofPartition lam)
                  (cosetActTuple (fun j : Fin N => (ofPartition ξ).rowLen j) q)) := by
    apply mul_right_cancel₀
      (alternant_ne_zero_of_injective (R := MvPolynomial (Fin N) ℤ) (injective_staircaseVec N))
    rw [Finset.sum_mul, Finset.sum_mul]
    calc
      ∑ γ : b.Partition,
          MvPolynomial.C (schurPoly (Fin N) ℤ γ) *
            (schurPoly (Fin N) (MvPolynomial (Fin N) ℤ) lam *
              schurPoly (Fin N) (MvPolynomial (Fin N) ℤ) γ) *
            alternant (Fin N) (MvPolynomial (Fin N) ℤ) (staircaseVec N)
        = ∑ γ : b.Partition,
            MvPolynomial.C (schurPoly (Fin N) ℤ γ) *
              (schurPoly (Fin N) (MvPolynomial (Fin N) ℤ) lam *
                schurPoly (Fin N) (MvPolynomial (Fin N) ℤ) γ *
                alternant (Fin N) (MvPolynomial (Fin N) ℤ) (staircaseVec N)) :=
          Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := hexp
      _ = ∑ ξ ∈ Finset.univ.filter (fun ξ : b.Partition => (ofPartition ξ).colLen 0 ≤ N),
            MvPolynomial.C (hsymmPart (Fin N) ℤ ξ) *
              (∑ q : Equiv.Perm (Fin N) ⧸
                  tupleStabilizer (fun j : Fin N => (ofPartition ξ).rowLen j),
                signedWeylSchur N (MvPolynomial (Fin N) ℤ)
                  (shiftedTuple N (ofPartition lam)
                    (cosetActTuple (fun j : Fin N => (ofPartition ξ).rowLen j) q))) *
              alternant (Fin N) (MvPolynomial (Fin N) ℤ) (staircaseVec N) := by
          refine Finset.sum_congr rfl fun ξ hξ => ?_
          have hξ_col : (ofPartition ξ).colLen 0 ≤ N := (Finset.mem_filter.mp hξ).2
          rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [prod_hsymm_cosetActTuple N ℤ ξ hξ_col q, signedWeylSchur_mul_alternant_staircase]
  ext d
  have hcoeff := congrArg (fun p => p.coeff d) hcancel
  simp only [MvPolynomial.coeff_sum] at hcoeff
  have hlhs_d :
      ∑ γ : b.Partition,
          (MvPolynomial.C (schurPoly (Fin N) ℤ γ) *
            (schurPoly (Fin N) (MvPolynomial (Fin N) ℤ) lam *
              schurPoly (Fin N) (MvPolynomial (Fin N) ℤ) γ)).coeff d =
        ∑ γ : b.Partition,
          ((schurPoly (Fin N) ℤ lam * schurPoly (Fin N) ℤ γ).coeff d) •
            schurPoly (Fin N) ℤ γ := by
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [MvPolynomial.coeff_C_mul, ← map_schurPoly (f := (C : ℤ →+* MvPolynomial (Fin N) ℤ)),
      ← map_schurPoly (f := (C : ℤ →+* MvPolynomial (Fin N) ℤ)), ← map_mul,
      MvPolynomial.coeff_map, mul_comm, MvPolynomial.C_mul']
  have hrhs_d :
      ∑ ξ ∈ Finset.univ.filter (fun ξ : b.Partition => (ofPartition ξ).colLen 0 ≤ N),
          (MvPolynomial.C (hsymmPart (Fin N) ℤ ξ) *
            ∑ q : Equiv.Perm (Fin N) ⧸
                tupleStabilizer (fun j : Fin N => (ofPartition ξ).rowLen j),
              signedWeylSchur N (MvPolynomial (Fin N) ℤ)
                (shiftedTuple N (ofPartition lam)
                  (cosetActTuple (fun j : Fin N => (ofPartition ξ).rowLen j) q))).coeff d =
        ∑ γ : b.Partition,
          (∑ ξ ∈ Finset.univ.filter (fun ξ : b.Partition => (ofPartition ξ).colLen 0 ≤ N),
            (kostkaNumber γ ξ : ℤ) *
              ∑ q : Equiv.Perm (Fin N) ⧸
                  tupleStabilizer (fun j : Fin N => (ofPartition ξ).rowLen j),
                (signedWeylSchur N ℤ
                  (shiftedTuple N (ofPartition lam)
                    (cosetActTuple (fun j : Fin N => (ofPartition ξ).rowLen j) q))).coeff d) •
            schurPoly (Fin N) ℤ γ := by
    calc
      _ = ∑ ξ ∈ Finset.univ.filter (fun ξ : b.Partition => (ofPartition ξ).colLen 0 ≤ N),
            (∑ q : Equiv.Perm (Fin N) ⧸
                tupleStabilizer (fun j : Fin N => (ofPartition ξ).rowLen j),
              (signedWeylSchur N ℤ
                (shiftedTuple N (ofPartition lam)
                  (cosetActTuple (fun j : Fin N => (ofPartition ξ).rowLen j) q))).coeff d) •
              hsymmPart (Fin N) ℤ ξ := by
          refine Finset.sum_congr rfl fun ξ _ => ?_
          rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum]
          have hmap : ∀ q,
              (signedWeylSchur N (MvPolynomial (Fin N) ℤ)
                (shiftedTuple N (ofPartition lam)
                  (cosetActTuple (fun j : Fin N => (ofPartition ξ).rowLen j) q))).coeff d =
                C ((signedWeylSchur N ℤ
                  (shiftedTuple N (ofPartition lam)
                    (cosetActTuple (fun j : Fin N => (ofPartition ξ).rowLen j) q))).coeff d) := by
            intro q
            rw [← map_signedWeylSchur (C : ℤ →+* MvPolynomial (Fin N) ℤ), MvPolynomial.coeff_map]
          simp_rw [hmap]
          rw [← map_sum, mul_comm, MvPolynomial.C_mul']
      _ = ∑ ξ ∈ Finset.univ.filter (fun ξ : b.Partition => (ofPartition ξ).colLen 0 ≤ N),
            ∑ γ : b.Partition,
              ((kostkaNumber γ ξ : ℤ) *
                ∑ q : Equiv.Perm (Fin N) ⧸
                    tupleStabilizer (fun j : Fin N => (ofPartition ξ).rowLen j),
                  (signedWeylSchur N ℤ
                    (shiftedTuple N (ofPartition lam)
                      (cosetActTuple (fun j : Fin N => (ofPartition ξ).rowLen j) q))).coeff d) •
                schurPoly (Fin N) ℤ γ := by
          refine Finset.sum_congr rfl fun ξ _ => ?_
          rw [hsymmPart_eq_sum_kostka_schurPoly (Fin N) ℤ ξ, Finset.smul_sum]
          refine Finset.sum_congr rfl fun γ _ => ?_
          rw [smul_smul, mul_comm]
      _ = _ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun γ _ => by rw [Finset.sum_smul]
  rw [hlhs_d, hrhs_d] at hcoeff
  let p : symmetricHomogeneousSubmodule (Fin N) ℤ b :=
    ⟨∑ γ : b.Partition,
        ((schurPoly (Fin N) ℤ lam * schurPoly (Fin N) ℤ γ).coeff d) • schurPoly (Fin N) ℤ γ,
      Submodule.sum_mem _ fun γ _ =>
        Submodule.smul_mem _ _ (schurPoly_mem_symmetricHomogeneousSubmodule γ)⟩
  have hmu_card : mu.parts.card ≤ Fintype.card (Fin N) := by
    rw [Fintype.card_fin, ← YoungDiagram.colLen_zero_ofPartition]; exact hmu
  have heq_d :
      (schurPoly (Fin N) ℤ lam * schurPoly (Fin N) ℤ mu).coeff d =
        ∑ ξ ∈ Finset.univ.filter (fun ξ : b.Partition => (ofPartition ξ).colLen 0 ≤ N),
          (kostkaNumber mu ξ : ℤ) *
            ∑ q : Equiv.Perm (Fin N) ⧸
                tupleStabilizer (fun j : Fin N => (ofPartition ξ).rowLen j),
              (signedWeylSchur N ℤ
                (shiftedTuple N (ofPartition lam)
                  (cosetActTuple (fun j : Fin N => (ofPartition ξ).rowLen j) q))).coeff d :=
    (schurPolyBasis_repr_of_coe_eq_sum (p := p) (by rfl) ⟨mu, hmu_card⟩).symm.trans
      (schurPolyBasis_repr_of_coe_eq_sum (p := p) hcoeff ⟨mu, hmu_card⟩)
  rw [heq_d, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_smul, MvPolynomial.coeff_sum, smul_eq_mul]
  symm
  refine Finset.sum_subset (fun ξ hξ => ?_) (fun ξ hξ hnot => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hξ ⊢; exact hξ.2
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hξ hnot
    rw [kostkaNumber_eq_zero_of_not_dominates (fun hd => hnot hd hξ)]; simp

/-- For partitions `lam` of `a` and `mu` of `b` with at most `N` parts, the product of Schur
polynomials `S_lam · S_mu` expands as a signed sum of Kostka numbers times Weyl-chamber-sorted
Schur polynomials over all partitions `ξ ⊴ mu` with at most `N` parts and coset representatives
`q ∈ S_N / G(ξ)`. -/
theorem main_theorem_schur_mul (N : ℕ) (R : Type*) [CommRing R]
    {a b : ℕ} (lam : a.Partition) (mu : b.Partition)
    (hlam : (ofPartition lam).colLen 0 ≤ N)
    (hmu : (ofPartition mu).colLen 0 ≤ N) :
    schurPoly (Fin N) R lam * schurPoly (Fin N) R mu =
      ∑ ξ ∈ Finset.univ.filter (fun ξ : b.Partition =>
          mu.Dominates ξ ∧ (ofPartition ξ).colLen 0 ≤ N),
        (kostkaNumber mu ξ : R) •
          ∑ q : Equiv.Perm (Fin N) ⧸
              tupleStabilizer (fun j : Fin N => (ofPartition ξ).rowLen j),
            signedWeylSchur N R
              (shiftedTuple N (ofPartition lam)
                (cosetActTuple (fun j : Fin N => (ofPartition ξ).rowLen j) q)) := by
  have hZ := congrArg (MvPolynomial.map (Int.castRingHom R))
    (main_theorem_schur_mul_int N lam mu hlam hmu)
  rw [map_mul, map_schurPoly, map_schurPoly, map_sum] at hZ
  rw [hZ]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  rw [map_zsmul, map_sum, natCast_zsmul, ← Nat.cast_smul_eq_nsmul R]
  congr 1
  exact Finset.sum_congr rfl fun q _ => map_signedWeylSchur (Int.castRingHom R) _

/-! ### Part 2: Shifted differences and Corollary 1 -/

/-- The shifted coordinate difference `(ν + ρ)_{η(j)} - (λ + ρ)_j` in `ℤ` for Young diagrams
`lam`, `nu` and a permutation `η ∈ S_N`. -/
def shiftedDiff (N : ℕ) (lam nu : YoungDiagram) (η : Equiv.Perm (Fin N)) (j : Fin N) : ℤ :=
  (nu.betaNumber N (η j) : ℤ) - (lam.betaNumber N j : ℤ)

/-- Unfolding lemma for `shiftedDiff`. -/
theorem shiftedDiff_def (N : ℕ) (lam nu : YoungDiagram) (η : Equiv.Perm (Fin N)) :
    shiftedDiff N lam nu η =
      fun j : Fin N => (nu.betaNumber N (η j) : ℤ) - (lam.betaNumber N j : ℤ) := by
  rfl

/-- Coordinate evaluation of `shiftedDiff`. -/
@[simp, grind =]
theorem shiftedDiff_apply (N : ℕ) (lam nu : YoungDiagram) (η : Equiv.Perm (Fin N)) (j : Fin N) :
    shiftedDiff N lam nu η j = (nu.betaNumber N (η j) : ℤ) - (lam.betaNumber N j : ℤ) := by
  rfl

/-- Non-negativity condition stating that every coordinate of `η(ν + ρ) - (λ + ρ)` is
non-negative. -/
def shiftedDiffNonneg (N : ℕ) (lam nu : YoungDiagram) (η : Equiv.Perm (Fin N)) : Prop :=
  ∀ j : Fin N, 0 ≤ shiftedDiff N lam nu η j

/-- Characterization of `shiftedDiffNonneg`. -/
@[simp, grind =]
theorem shiftedDiffNonneg_iff (N : ℕ) (lam nu : YoungDiagram) (η : Equiv.Perm (Fin N)) :
    shiftedDiffNonneg N lam nu η ↔ ∀ j : Fin N, 0 ≤ shiftedDiff N lam nu η j := by
  rfl

/-- Constructive decidability of `shiftedDiffNonneg`. -/
instance instDecidableShiftedDiffNonneg (N : ℕ) (lam nu : YoungDiagram)
    (η : Equiv.Perm (Fin N)) : Decidable (shiftedDiffNonneg N lam nu η) :=
  decidable_of_iff (∀ j : Fin N, 0 ≤ shiftedDiff N lam nu η j)
    (shiftedDiffNonneg_iff N lam nu η).symm

private theorem betaNumber_add_shiftedDiff_toNat {N : ℕ} {lam nu : YoungDiagram}
    {η : Equiv.Perm (Fin N)} (hη : shiftedDiffNonneg N lam nu η) (j : Fin N) :
    lam.betaNumber N j + (shiftedDiff N lam nu η j).toNat = nu.betaNumber N (η j) := by
  have hj : 0 ≤ shiftedDiff N lam nu η j := hη j
  have hcast : ((lam.betaNumber N j + (shiftedDiff N lam nu η j).toNat : ℕ) : ℤ) =
      (nu.betaNumber N (η j) : ℤ) := by
    rw [Nat.cast_add, Int.toNat_of_nonneg hj, shiftedDiff_apply]; ring
  exact Int.ofNat.inj hcast

private theorem sum_shiftedDiff_toNat {N a b : ℕ} (lam : a.Partition) (nu : (a + b).Partition)
    (η : Equiv.Perm (Fin N))
    (hlam : (ofPartition lam).colLen 0 ≤ N)
    (hnu : (ofPartition nu).colLen 0 ≤ N)
    (hη : shiftedDiffNonneg N (ofPartition lam) (ofPartition nu) η) :
    ∑ j : Fin N, (shiftedDiff N (ofPartition lam) (ofPartition nu) η j).toNat = b := by
  have hsum :
      ∑ j : Fin N, ((ofPartition lam).betaNumber N j +
          (shiftedDiff N (ofPartition lam) (ofPartition nu) η j).toNat) =
        ∑ j : Fin N, (ofPartition nu).betaNumber N (η j) :=
    Finset.sum_congr rfl fun j _ => betaNumber_add_shiftedDiff_toNat hη j
  rw [Finset.sum_add_distrib,
    Equiv.sum_comp η (fun j : Fin N => (ofPartition nu).betaNumber N j),
    YoungDiagram.sum_betaNumber (ofPartition lam) hlam,
    YoungDiagram.sum_betaNumber (ofPartition nu) hnu,
    card_ofPartition lam, card_ofPartition nu] at hsum
  omega

/-- The partition of `b` obtained by sorting the non-negative tuple
`j ↦ (η(ν + ρ)_j - (λ + ρ)_j).toNat` into weakly decreasing order. -/
def sortedDiffPartition (N : ℕ) {a b : ℕ} (lam : a.Partition) (nu : (a + b).Partition)
    (η : Equiv.Perm (Fin N))
    (hlam : (ofPartition lam).colLen 0 ≤ N)
    (hnu : (ofPartition nu).colLen 0 ≤ N)
    (hη : shiftedDiffNonneg N (ofPartition lam) (ofPartition nu) η) : b.Partition :=
  tupleToPartition
    (fun j : Fin N => (shiftedDiff N (ofPartition lam) (ofPartition nu) η j).toNat)
    (sum_shiftedDiff_toNat lam nu η hlam hnu hη)

/-- Row lengths of `ofPartition (sortedDiffPartition N lam nu η hlam hnu hη)` on `Fin N`. -/
theorem rowLen_ofPartition_sortedDiffPartition (N : ℕ) {a b : ℕ} (lam : a.Partition)
    (nu : (a + b).Partition) (η : Equiv.Perm (Fin N))
    (hlam : (ofPartition lam).colLen 0 ≤ N)
    (hnu : (ofPartition nu).colLen 0 ≤ N)
    (hη : shiftedDiffNonneg N (ofPartition lam) (ofPartition nu) η) (i : Fin N) :
    (ofPartition (sortedDiffPartition N lam nu η hlam hnu hη)).rowLen i =
      (shiftedDiff N (ofPartition lam) (ofPartition nu) η
        (Tuple.sortDesc
          (fun j : Fin N =>
            (shiftedDiff N (ofPartition lam) (ofPartition nu) η j).toNat) i)).toNat :=
  rowLen_ofPartition_tupleToPartition _ _ i

/-- The sorted difference partition has at most `N` parts. -/
theorem colLen_zero_ofPartition_sortedDiffPartition_le (N : ℕ) {a b : ℕ} (lam : a.Partition)
    (nu : (a + b).Partition) (η : Equiv.Perm (Fin N))
    (hlam : (ofPartition lam).colLen 0 ≤ N)
    (hnu : (ofPartition nu).colLen 0 ≤ N)
    (hη : shiftedDiffNonneg N (ofPartition lam) (ofPartition nu) η) :
    (ofPartition (sortedDiffPartition N lam nu η hlam hnu hη)).colLen 0 ≤ N :=
  colLen_zero_ofPartition_tupleToPartition_le _ _

private theorem card_weylChamberDiagram_shiftedTuple {N a b : ℕ} (lam : a.Partition)
    (hlam : (ofPartition lam).colLen 0 ≤ N) {k : Fin N → ℕ} (hk : ∑ j : Fin N, k j = b)
    (hinj : Function.Injective (shiftedTuple N (ofPartition lam) k)) :
    (weylChamberDiagram (shiftedTuple N (ofPartition lam) k)).card = a + b := by
  set β := shiftedTuple N (ofPartition lam) k
  have hcard :
      (weylChamberDiagram β).card = ∑ i : Fin N, (β (weylChamberPerm β i) - staircaseVec N i) := by
    rw [YoungDiagram.card_eq_sum_range_rowLen _ (colLen_zero_weylChamberDiagram_le β),
      ← Fin.sum_univ_eq_sum_range (fun i => (weylChamberDiagram β).rowLen i) N]
    exact Finset.sum_congr rfl fun i _ => rowLen_weylChamberDiagram hinj i
  have hsum_add :
      (weylChamberDiagram β).card + ∑ i : Fin N, staircaseVec N i =
        ∑ i : Fin N, β (weylChamberPerm β i) := by
    rw [hcard, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ =>
      Nat.sub_add_cancel (staircaseVec_le_comp_weylChamberPerm hinj i)
  rw [Equiv.sum_comp (weylChamberPerm β) β] at hsum_add
  have hsum_β : ∑ i : Fin N, β i = a + b + ∑ i : Fin N, staircaseVec N i := by
    have h1 : ∑ i : Fin N, β i = ∑ i : Fin N, ((ofPartition lam).betaNumber N i + k i) :=
      Finset.sum_congr rfl fun i _ => shiftedTuple_eq_betaNumber_add N (ofPartition lam) k i
    have hstair : ∑ i : Fin N, staircaseVec N i = ∑ i : Fin N, (N - 1 - (i : ℕ)) :=
      Finset.sum_congr rfl fun i _ => staircaseVec_apply N i
    rw [h1, Finset.sum_add_distrib, YoungDiagram.sum_betaNumber (ofPartition lam) hlam,
      card_ofPartition lam, hk, hstair]
    omega
  omega

private theorem signedWeylSchur_mem_symmetricHomogeneous {N a b : ℕ} (lam : a.Partition)
    (hlam : (ofPartition lam).colLen 0 ≤ N) {k : Fin N → ℕ} (hk : ∑ j : Fin N, k j = b) :
    signedWeylSchur N ℤ (shiftedTuple N (ofPartition lam) k) ∈
      symmetricHomogeneousSubmodule (Fin N) ℤ (a + b) := by
  set β := shiftedTuple N (ofPartition lam) k
  by_cases hinj : Function.Injective β
  · rw [signedWeylSchur_of_injective hinj, Units.smul_def]
    have hcard := card_weylChamberDiagram_shiftedTuple lam hlam hk hinj
    let γ : (a + b).Partition := (weylChamberDiagram β).toPartition hcard
    have hschur : diagramSchurPoly N ℤ (weylChamberDiagram β) = schurPoly (Fin N) ℤ γ := by
      rw [schurPoly_fin_eq_diagramSchurPoly, YoungDiagram.ofPartition_toPartition]
    rw [hschur]
    exact Submodule.smul_mem _ _ (schurPoly_mem_symmetricHomogeneousSubmodule γ)
  · rw [signedWeylSchur_of_not_injective hinj]; exact Submodule.zero_mem _

private theorem repr_signedWeylSchur_of_eq {N a b : ℕ} (lam : a.Partition)
    (nu : (a + b).Partition) (hlam : (ofPartition lam).colLen 0 ≤ N)
    (hnu : (ofPartition nu).colLen 0 ≤ N) {k : Fin N → ℕ} (hk : ∑ j : Fin N, k j = b)
    (hinj : Function.Injective (shiftedTuple N (ofPartition lam) k))
    (hdiag : weylChamberDiagram (shiftedTuple N (ofPartition lam) k) = ofPartition nu) :
    (schurPolyBasis (Fin N) ℤ (a + b)).repr
      ⟨signedWeylSchur N ℤ (shiftedTuple N (ofPartition lam) k),
        signedWeylSchur_mem_symmetricHomogeneous lam hlam hk⟩
      ⟨nu, by rw [Fintype.card_fin, ← YoungDiagram.colLen_zero_ofPartition]; exact hnu⟩ =
      (Equiv.Perm.sign (weylChamberPerm (shiftedTuple N (ofPartition lam) k)) : ℤ) := by
  let β := shiftedTuple N (ofPartition lam) k
  have hnu_card : nu.parts.card ≤ Fintype.card (Fin N) := by
    rw [Fintype.card_fin, ← YoungDiagram.colLen_zero_ofPartition]; exact hnu
  have hsub :
      (⟨signedWeylSchur N ℤ β, signedWeylSchur_mem_symmetricHomogeneous lam hlam hk⟩ :
        symmetricHomogeneousSubmodule (Fin N) ℤ (a + b)) =
        (Equiv.Perm.sign (weylChamberPerm β) : ℤ) •
          schurPolyBasis (Fin N) ℤ (a + b) ⟨nu, hnu_card⟩ := by
    apply Subtype.ext
    change signedWeylSchur N ℤ β =
      (Equiv.Perm.sign (weylChamberPerm β) : ℤ) •
        ((schurPolyBasis (Fin N) ℤ (a + b) ⟨nu, hnu_card⟩ :
          symmetricHomogeneousSubmodule (Fin N) ℤ (a + b)) : MvPolynomial (Fin N) ℤ)
    rw [coe_schurPolyBasis, schurPoly_fin_eq_diagramSchurPoly, ← hdiag,
      signedWeylSchur_of_injective hinj, Units.smul_def]
  change (schurPolyBasis (Fin N) ℤ (a + b)).repr
    ⟨signedWeylSchur N ℤ β, signedWeylSchur_mem_symmetricHomogeneous lam hlam hk⟩
    ⟨nu, hnu_card⟩ = (Equiv.Perm.sign (weylChamberPerm β) : ℤ)
  rw [hsub, map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
    smul_eq_mul, mul_one]

private theorem repr_signedWeylSchur_of_ne {N a b : ℕ} (lam : a.Partition)
    (nu : (a + b).Partition) (hlam : (ofPartition lam).colLen 0 ≤ N)
    (hnu : (ofPartition nu).colLen 0 ≤ N) {k : Fin N → ℕ} (hk : ∑ j : Fin N, k j = b)
    (hne : ¬ (Function.Injective (shiftedTuple N (ofPartition lam) k) ∧
      weylChamberDiagram (shiftedTuple N (ofPartition lam) k) = ofPartition nu)) :
    (schurPolyBasis (Fin N) ℤ (a + b)).repr
      ⟨signedWeylSchur N ℤ (shiftedTuple N (ofPartition lam) k),
        signedWeylSchur_mem_symmetricHomogeneous lam hlam hk⟩
      ⟨nu, by rw [Fintype.card_fin, ← YoungDiagram.colLen_zero_ofPartition]; exact hnu⟩ = 0 := by
  let β := shiftedTuple N (ofPartition lam) k
  have hnu_card : nu.parts.card ≤ Fintype.card (Fin N) := by
    rw [Fintype.card_fin, ← YoungDiagram.colLen_zero_ofPartition]; exact hnu
  change (schurPolyBasis (Fin N) ℤ (a + b)).repr
    ⟨signedWeylSchur N ℤ β, signedWeylSchur_mem_symmetricHomogeneous lam hlam hk⟩
    ⟨nu, hnu_card⟩ = 0
  by_cases hinj : Function.Injective β
  · have hdiag : weylChamberDiagram β ≠ ofPartition nu := fun h => hne ⟨hinj, h⟩
    have hcard := card_weylChamberDiagram_shiftedTuple lam hlam hk hinj
    let γ : (a + b).Partition := (weylChamberDiagram β).toPartition hcard
    have hγ_diag : ofPartition γ = weylChamberDiagram β :=
      YoungDiagram.ofPartition_toPartition hcard
    have hγ_card : γ.parts.card ≤ Fintype.card (Fin N) := by
      rw [Fintype.card_fin, ← YoungDiagram.colLen_zero_ofPartition, hγ_diag]
      exact colLen_zero_weylChamberDiagram_le β
    have hsub :
        (⟨signedWeylSchur N ℤ β, signedWeylSchur_mem_symmetricHomogeneous lam hlam hk⟩ :
          symmetricHomogeneousSubmodule (Fin N) ℤ (a + b)) =
          (Equiv.Perm.sign (weylChamberPerm β) : ℤ) •
            schurPolyBasis (Fin N) ℤ (a + b) ⟨γ, hγ_card⟩ := by
      apply Subtype.ext
      change signedWeylSchur N ℤ β =
        (Equiv.Perm.sign (weylChamberPerm β) : ℤ) •
          ((schurPolyBasis (Fin N) ℤ (a + b) ⟨γ, hγ_card⟩ :
            symmetricHomogeneousSubmodule (Fin N) ℤ (a + b)) : MvPolynomial (Fin N) ℤ)
      rw [coe_schurPolyBasis, schurPoly_fin_eq_diagramSchurPoly, hγ_diag,
        signedWeylSchur_of_injective hinj, Units.smul_def]
    have hγ_ne : (⟨γ, hγ_card⟩ :
        {p : (a + b).Partition // p.parts.card ≤ Fintype.card (Fin N)}) ≠ ⟨nu, hnu_card⟩ := by
      intro h
      apply hdiag
      rw [← hγ_diag]
      exact congrArg (fun x => ofPartition x.1) h
    rw [hsub, map_smul, Module.Basis.repr_self, Finsupp.smul_apply,
      Finsupp.single_eq_of_ne hγ_ne.symm, smul_zero]
  · have hzero :
        (⟨signedWeylSchur N ℤ β, signedWeylSchur_mem_symmetricHomogeneous lam hlam hk⟩ :
          symmetricHomogeneousSubmodule (Fin N) ℤ (a + b)) = 0 := by
      apply Subtype.ext; exact signedWeylSchur_of_not_injective hinj
    rw [hzero, map_zero, Finsupp.zero_apply]

private theorem shiftedDiff_of_weylChamberDiagram_eq {N a b : ℕ} (lam : a.Partition)
    (nu : (a + b).Partition) {k : Fin N → ℕ}
    (hinj : Function.Injective (shiftedTuple N (ofPartition lam) k))
    (hdiag : weylChamberDiagram (shiftedTuple N (ofPartition lam) k) = ofPartition nu) :
    let η := (weylChamberPerm (shiftedTuple N (ofPartition lam) k)).symm
    shiftedDiffNonneg N (ofPartition lam) (ofPartition nu) η ∧
      (fun j : Fin N => (shiftedDiff N (ofPartition lam) (ofPartition nu) η j).toNat) = k := by
  intro η
  have hval : ∀ j : Fin N, shiftedDiff N (ofPartition lam) (ofPartition nu) η j = (k j : ℤ) := by
    intro j
    have h1 := betaNumber_weylChamberDiagram hinj (η j)
    rw [hdiag] at h1
    have h2 : weylChamberPerm (shiftedTuple N (ofPartition lam) k) (η j) = j :=
      Equiv.apply_symm_apply _ j
    rw [h2, shiftedTuple_eq_betaNumber_add] at h1
    rw [shiftedDiff_apply, h1]; omega
  refine ⟨fun j => by rw [hval j]; exact Int.natCast_nonneg _, ?_⟩
  funext j; rw [hval j, Int.toNat_natCast]

private theorem weylChamber_of_shiftedDiffNonneg {N a b : ℕ} (lam : a.Partition)
    (nu : (a + b).Partition) (η : Equiv.Perm (Fin N))
    (hnu : (ofPartition nu).colLen 0 ≤ N)
    (hη : shiftedDiffNonneg N (ofPartition lam) (ofPartition nu) η) :
    let k : Fin N → ℕ :=
      fun j => (shiftedDiff N (ofPartition lam) (ofPartition nu) η j).toNat
    Function.Injective (shiftedTuple N (ofPartition lam) k) ∧
      weylChamberPerm (shiftedTuple N (ofPartition lam) k) = η.symm ∧
      weylChamberDiagram (shiftedTuple N (ofPartition lam) k) = ofPartition nu := by
  intro k
  have hβ : shiftedTuple N (ofPartition lam) k =
      fun j : Fin N => (ofPartition nu).betaNumber N (η j) := by
    funext j; rw [shiftedTuple_eq_betaNumber_add]; exact betaNumber_add_shiftedDiff_toNat hη j
  have hstrict : StrictAnti (fun i : Fin N => (ofPartition nu).betaNumber N i) :=
    YoungDiagram.strictAnti_betaNumber (ofPartition nu) N
  have hinj : Function.Injective (shiftedTuple N (ofPartition lam) k) := by
    rw [hβ]; exact hstrict.injective.comp η.injective
  have hperm : weylChamberPerm (shiftedTuple N (ofPartition lam) k) = η.symm := by
    symm
    apply eq_weylChamberPerm_of_strictAnti hinj
    have hcomp : shiftedTuple N (ofPartition lam) k ∘ η.symm =
        fun i : Fin N => (ofPartition nu).betaNumber N i := by
      funext i; simp [hβ]
    rw [hcomp]; exact hstrict
  have hdiag : weylChamberDiagram (shiftedTuple N (ofPartition lam) k) = ofPartition nu := by
    apply YoungDiagram.eq_of_betaNumber_eq (colLen_zero_weylChamberDiagram_le _) hnu
    intro i hi
    have h1 := betaNumber_weylChamberDiagram hinj ⟨i, hi⟩
    rw [hperm] at h1
    have h2 : shiftedTuple N (ofPartition lam) k (η.symm ⟨i, hi⟩) =
        (ofPartition nu).betaNumber N i := by
      rw [hβ]; simp
    exact h1.trans h2
  exact ⟨hinj, hperm, hdiag⟩

private theorem finsupp_sum_apply {ι α M : Type*} [AddCommMonoid M]
    (s : Finset ι) (f : ι → α →₀ M) (a : α) :
    (∑ x ∈ s, f x) a = ∑ x ∈ s, f x a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => simp only [Finset.sum_insert hx, Finsupp.add_apply, ih]

/-- The Littlewood–Richardson coefficient `c_{λ μ}^ν` equals the signed sum over permutations
`η ∈ S_N` of Kostka numbers `K_{μ, ψ(η)}`, restricted to permutations for which
`η(ν + ρ) - (λ + ρ)` is non-negative and its dominant rearrangement `ψ(η)` is dominated by `μ`. -/
theorem corollary1_lrCoeff_eq_signed_sum_kostka (N : ℕ) {a b : ℕ}
    (lam : a.Partition) (mu : b.Partition) (nu : (a + b).Partition)
    (hlam : (ofPartition lam).colLen 0 ≤ N)
    (hmu : (ofPartition mu).colLen 0 ≤ N)
    (hnu : (ofPartition nu).colLen 0 ≤ N) :
    (littlewoodRichardsonCoeff lam mu nu : ℤ) =
      ∑ η : Equiv.Perm (Fin N),
        if hη : shiftedDiffNonneg N (ofPartition lam) (ofPartition nu) η then
          if mu.Dominates (sortedDiffPartition N lam nu η hlam hnu hη) then
            (Equiv.Perm.sign η : ℤ) *
              (kostkaNumber mu (sortedDiffPartition N lam nu η hlam hnu hη) : ℤ)
          else 0
        else 0 := by
  classical
  have hmain := main_theorem_schur_mul N ℤ lam mu hlam hmu
  have hnu_card : nu.parts.card ≤ Fintype.card (Fin N) := by
    rw [Fintype.card_fin, ← YoungDiagram.colLen_zero_ofPartition]; exact hnu
  let lhs_sub : symmetricHomogeneousSubmodule (Fin N) ℤ (a + b) :=
    ⟨schurPoly (Fin N) ℤ lam * schurPoly (Fin N) ℤ mu, by
      rw [schurPoly_mul_eq_sum_lr]
      exact Submodule.sum_mem _ fun γ _ => by
        rw [← Nat.cast_smul_eq_nsmul ℤ]
        exact Submodule.smul_mem _ _ (schurPoly_mem_symmetricHomogeneousSubmodule γ)⟩
  have hlhs_repr :
      (schurPolyBasis (Fin N) ℤ (a + b)).repr lhs_sub ⟨nu, hnu_card⟩ =
        (littlewoodRichardsonCoeff lam mu nu : ℤ) := by
    have hsum : (lhs_sub : MvPolynomial (Fin N) ℤ) =
        ∑ γ : (a + b).Partition,
          (littlewoodRichardsonCoeff lam mu γ : ℤ) • schurPoly (Fin N) ℤ γ := by
      change schurPoly (Fin N) ℤ lam * schurPoly (Fin N) ℤ mu = _
      rw [schurPoly_mul_eq_sum_lr]
      exact Finset.sum_congr rfl fun γ _ => (Nat.cast_smul_eq_nsmul ℤ _ _).symm
    exact schurPolyBasis_repr_of_coe_eq_sum hsum ⟨nu, hnu_card⟩
  have hmain_pi :
      schurPoly (Fin N) ℤ lam * schurPoly (Fin N) ℤ mu =
        ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin N)) b,
          if hk : ∑ j : Fin N, k j = b then
            (kostkaNumber mu (tupleToPartition k hk) : ℤ) •
              signedWeylSchur N ℤ (shiftedTuple N (ofPartition lam) k)
          else 0 := by
    rw [hmain]
    have hdrop :
        ∑ ξ ∈ Finset.univ.filter (fun ξ : b.Partition =>
            mu.Dominates ξ ∧ (ofPartition ξ).colLen 0 ≤ N),
          (kostkaNumber mu ξ : ℤ) •
            ∑ q : Equiv.Perm (Fin N) ⧸
                tupleStabilizer (fun j : Fin N => (ofPartition ξ).rowLen j),
              signedWeylSchur N ℤ
                (shiftedTuple N (ofPartition lam)
                  (cosetActTuple (fun j : Fin N => (ofPartition ξ).rowLen j) q)) =
        ∑ ξ ∈ Finset.univ.filter (fun ξ : b.Partition => (ofPartition ξ).colLen 0 ≤ N),
          ∑ q : Equiv.Perm (Fin N) ⧸
              tupleStabilizer (fun j : Fin N => (ofPartition ξ).rowLen j),
            (kostkaNumber mu ξ : ℤ) •
              signedWeylSchur N ℤ
                (shiftedTuple N (ofPartition lam)
                  (cosetActTuple (fun j : Fin N => (ofPartition ξ).rowLen j) q)) := by
      simp_rw [Finset.smul_sum]
      refine Finset.sum_subset (fun ξ hξ => ?_) (fun ξ hξ hnot => ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hξ ⊢; exact hξ.2
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hξ hnot
        simp [kostkaNumber_eq_zero_of_not_dominates (fun hd => hnot hd hξ)]
    rw [hdrop, sum_piAntidiag_eq_sum_partition_coset]
    refine Finset.sum_congr rfl fun ξ hξ => ?_
    have hξ_col : (ofPartition ξ).colLen 0 ≤ N := (Finset.mem_filter.mp hξ).2
    refine Finset.sum_congr rfl fun q _ => ?_
    let k := cosetActTuple (fun j : Fin N => (ofPartition ξ).rowLen j) q
    have hk : ∑ j : Fin N, k j = b := by
      induction q using Quotient.inductionOn' with | h σ =>
      simp only [k, cosetActTuple_mk, permActTuple_apply]
      rw [Equiv.sum_comp σ.symm (fun j : Fin N => (ofPartition ξ).rowLen j)]
      exact sum_rowLen_fin_ofPartition ξ hξ_col
    simp only [k, hk, ↓reduceDIte]
    have hξ_eq : tupleToPartition k hk = ξ := by
      apply YoungDiagram.ofPartition_injective
      rw [ofPartition_tupleToPartition, ← YoungDiagram.ofRowLensFin_rowLen (ofPartition ξ) hξ_col]
      congr 1
      induction q using Quotient.inductionOn' with | h σ =>
      have hcomp :
          (fun j : Fin N => (ofPartition ξ).rowLen j) ∘ (σ.symm * Tuple.sortDesc k) =
            k ∘ Tuple.sortDesc k := by
        funext j; simp [k, permActTuple_apply]
      exact (antitone_eq_of_comp_perm (fun _ _ hij => (ofPartition ξ).rowLen_anti _ _ hij)
        (Tuple.antitone_sortDesc k) (σ.symm * Tuple.sortDesc k) hcomp).symm
    rw [hξ_eq]
  let term : (Fin N → ℕ) → symmetricHomogeneousSubmodule (Fin N) ℤ (a + b) := fun k =>
    if hk : ∑ j : Fin N, k j = b then
      (kostkaNumber mu (tupleToPartition k hk) : ℤ) •
        ⟨signedWeylSchur N ℤ (shiftedTuple N (ofPartition lam) k),
          signedWeylSchur_mem_symmetricHomogeneous lam hlam hk⟩
    else 0
  have hlhs_eq : lhs_sub = ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin N)) b, term k := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    change schurPoly (Fin N) ℤ lam * schurPoly (Fin N) ℤ mu = _
    rw [hmain_pi]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [term]; split_ifs <;> rfl
  rw [← hlhs_repr, hlhs_eq, map_sum, finsupp_sum_apply]
  have hpi_sum :
      ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin N)) b,
          (schurPolyBasis (Fin N) ℤ (a + b)).repr (term k) ⟨nu, hnu_card⟩ =
        ∑ k ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin N)) b).filter
            (fun k => Function.Injective (shiftedTuple N (ofPartition lam) k) ∧
              weylChamberDiagram (shiftedTuple N (ofPartition lam) k) = ofPartition nu),
          if hk : ∑ j : Fin N, k j = b then
            (kostkaNumber mu (tupleToPartition k hk) : ℤ) *
              (Equiv.Perm.sign (weylChamberPerm (shiftedTuple N (ofPartition lam) k)) : ℤ)
          else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k hk_mem => ?_
    have hk : ∑ j : Fin N, k j = b := (Finset.mem_piAntidiag.mp hk_mem).1
    dsimp only [term]
    simp only [hk, ↓reduceDIte, map_smul, Finsupp.smul_apply, smul_eq_mul]
    split_ifs with hcond
    · rw [repr_signedWeylSchur_of_eq lam nu hlam hnu hk hcond.1 hcond.2]
    · rw [repr_signedWeylSchur_of_ne lam nu hlam hnu hk hcond, mul_zero]
  rw [hpi_sum]
  symm
  have hfilt_eta :
      (∑ η : Equiv.Perm (Fin N),
        if hη : shiftedDiffNonneg N (ofPartition lam) (ofPartition nu) η then
          if mu.Dominates (sortedDiffPartition N lam nu η hlam hnu hη) then
            (Equiv.Perm.sign η : ℤ) *
              (kostkaNumber mu (sortedDiffPartition N lam nu η hlam hnu hη) : ℤ)
          else 0
        else 0) =
      ∑ η ∈ Finset.univ.filter (fun η : Equiv.Perm (Fin N) =>
          shiftedDiffNonneg N (ofPartition lam) (ofPartition nu) η),
        if hη : shiftedDiffNonneg N (ofPartition lam) (ofPartition nu) η then
          if mu.Dominates (sortedDiffPartition N lam nu η hlam hnu hη) then
            (Equiv.Perm.sign η : ℤ) *
              (kostkaNumber mu (sortedDiffPartition N lam nu η hlam hnu hη) : ℤ)
          else 0
        else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun η _ => ?_
    split_ifs <;> rfl
  rw [hfilt_eta]
  refine Finset.sum_bij
    (fun η _ => fun j : Fin N =>
      (shiftedDiff N (ofPartition lam) (ofPartition nu) η j).toNat)
    ?_ ?_ ?_ ?_
  · intro η hη_mem
    have hη : shiftedDiffNonneg N (ofPartition lam) (ofPartition nu) η :=
      (Finset.mem_filter.mp hη_mem).2
    have hwc := weylChamber_of_shiftedDiffNonneg lam nu η hnu hη
    rw [Finset.mem_filter, Finset.mem_piAntidiag]
    exact ⟨⟨sum_shiftedDiff_toNat lam nu η hlam hnu hη, fun i _ => Finset.mem_univ i⟩,
      hwc.1, hwc.2.2⟩
  · intro η₁ hη₁_mem η₂ hη₂_mem hEq
    have hη₁ : shiftedDiffNonneg N (ofPartition lam) (ofPartition nu) η₁ :=
      (Finset.mem_filter.mp hη₁_mem).2
    have hη₂ : shiftedDiffNonneg N (ofPartition lam) (ofPartition nu) η₂ :=
      (Finset.mem_filter.mp hη₂_mem).2
    have h1 := (weylChamber_of_shiftedDiffNonneg lam nu η₁ hnu hη₁).2.1
    have h2 := (weylChamber_of_shiftedDiffNonneg lam nu η₂ hnu hη₂).2.1
    rw [hEq] at h1
    exact Equiv.symm_bijective.injective (h1.symm.trans h2)
  · intro k hk_mem
    rcases Finset.mem_filter.mp hk_mem with ⟨_, hinj, hdiag⟩
    have hsd := shiftedDiff_of_weylChamberDiagram_eq lam nu hinj hdiag
    exact ⟨(weylChamberPerm (shiftedTuple N (ofPartition lam) k)).symm,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsd.1⟩, hsd.2⟩
  · intro η hη_mem
    have hη : shiftedDiffNonneg N (ofPartition lam) (ofPartition nu) η :=
      (Finset.mem_filter.mp hη_mem).2
    have hk : ∑ j : Fin N, (shiftedDiff N (ofPartition lam) (ofPartition nu) η j).toNat = b :=
      sum_shiftedDiff_toNat lam nu η hlam hnu hη
    have hwc := weylChamber_of_shiftedDiffNonneg lam nu η hnu hη
    simp only [hη, hk, ↓reduceDIte, hwc.2.1, Equiv.Perm.sign_symm]
    change (if mu.Dominates (sortedDiffPartition N lam nu η hlam hnu hη) then
        (Equiv.Perm.sign η : ℤ) *
          (kostkaNumber mu (sortedDiffPartition N lam nu η hlam hnu hη) : ℤ)
      else 0) =
      (kostkaNumber mu (sortedDiffPartition N lam nu η hlam hnu hη) : ℤ) *
        (Equiv.Perm.sign η : ℤ)
    split_ifs with hdom
    · ring
    · rw [kostkaNumber_eq_zero_of_not_dominates hdom]; simp

private theorem degree_equivFunOnFinite_symm {N b : ℕ} (k : Fin N → ℕ)
    (hk : ∑ j : Fin N, k j = b) :
    (Finsupp.equivFunOnFinite.symm k).degree = b := by
  let d : Fin N →₀ ℕ := Finsupp.equivFunOnFinite.symm k
  change ∑ i ∈ d.support, d i = b
  rw [Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => Finsupp.notMem_support_iff.mp hi)]
  exact hk

private theorem weightPartition_eq_tupleToPartition {N b : ℕ} (k : Fin N → ℕ)
    (hk : ∑ j : Fin N, k j = b) :
    weightPartition (Finsupp.equivFunOnFinite.symm k) (degree_equivFunOnFinite_symm k hk) =
      tupleToPartition k hk := by
  let d : Fin N →₀ ℕ := Finsupp.equivFunOnFinite.symm k
  ext : 1
  rw [weightPartition_parts]
  have h1 : (tupleToPartition k hk).parts =
      ((ofPartition (tupleToPartition k hk)).rowLens : Multiset ℕ) := by
    rw [YoungDiagram.rowLens_ofPartition_eq_sort_parts, Multiset.sort_eq]
  rw [h1, YoungDiagram.coe_rowLens]
  have hcol : (ofPartition (tupleToPartition k hk)).colLen 0 ≤ N :=
    colLen_zero_ofPartition_tupleToPartition_le k hk
  have hsupp_map :
      (Finset.range ((ofPartition (tupleToPartition k hk)).colLen 0)).val.map
          (ofPartition (tupleToPartition k hk)).rowLen =
        (Finset.univ.val.map (fun j : Fin N =>
          (ofPartition (tupleToPartition k hk)).rowLen j)).filter (0 < ·) := by
    have hrange_fin :
        Finset.univ.val.map (fun j : Fin N => (ofPartition (tupleToPartition k hk)).rowLen j) =
          (Finset.range N).val.map (ofPartition (tupleToPartition k hk)).rowLen := by
      rw [← map_val_univ_fin N, Multiset.map_map]; rfl
    rw [hrange_fin, Multiset.filter_map]
    have hfilt :
        (Finset.range N).val.filter
            ((fun x => 0 < x) ∘ (ofPartition (tupleToPartition k hk)).rowLen) =
          (Finset.range ((ofPartition (tupleToPartition k hk)).colLen 0)).val := by
      have hset :
          (Finset.range N).filter
              (fun i => 0 < (ofPartition (tupleToPartition k hk)).rowLen i) =
            Finset.range ((ofPartition (tupleToPartition k hk)).colLen 0) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨_, hpos⟩
          exact YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr hpos)
        · intro hi
          exact ⟨lt_of_lt_of_le hi hcol,
            YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hi)⟩
      exact congrArg Finset.val hset
    rw [hfilt]
  rw [hsupp_map]
  have hrow_perm :
      Finset.univ.val.map (fun j : Fin N => (ofPartition (tupleToPartition k hk)).rowLen j) =
        Finset.univ.val.map k := by
    have hfun : (fun j : Fin N => (ofPartition (tupleToPartition k hk)).rowLen j) =
        k ∘ Tuple.sortDesc k :=
      funext (rowLen_ofPartition_tupleToPartition k hk)
    rw [hfun, ← Multiset.map_map, map_univ_val_perm]
  rw [hrow_perm, Multiset.filter_map]
  have hsupp : d.support = Finset.univ.filter (fun j : Fin N => 0 < k j) := by
    ext j; simp [d, Nat.pos_iff_ne_zero]
  rw [hsupp]; rfl

/-- Reformulation of the signed-sum formula for Littlewood–Richardson coefficients directly in
terms of monomial coefficients of the Schur polynomial `S_μ`. -/
theorem corollary1_lrCoeff_eq_sum_coeff_schurPoly (N : ℕ) {a b : ℕ}
    (lam : a.Partition) (mu : b.Partition) (nu : (a + b).Partition)
    (hlam : (ofPartition lam).colLen 0 ≤ N)
    (hmu : (ofPartition mu).colLen 0 ≤ N)
    (hnu : (ofPartition nu).colLen 0 ≤ N) :
    (littlewoodRichardsonCoeff lam mu nu : ℤ) =
      ∑ η : Equiv.Perm (Fin N),
        if _ : shiftedDiffNonneg N (ofPartition lam) (ofPartition nu) η then
          (Equiv.Perm.sign η : ℤ) *
            (schurPoly (Fin N) ℤ mu).coeff
              (Finsupp.equivFunOnFinite.symm fun j =>
                (shiftedDiff N (ofPartition lam) (ofPartition nu) η j).toNat)
        else 0 := by
  rw [corollary1_lrCoeff_eq_signed_sum_kostka N lam mu nu hlam hmu hnu]
  refine Finset.sum_congr rfl fun η _ => ?_
  split_ifs with hη hdom
  · congr 1
    let k : Fin N → ℕ :=
      fun j => (shiftedDiff N (ofPartition lam) (ofPartition nu) η j).toNat
    have hk : ∑ j : Fin N, k j = b := sum_shiftedDiff_toNat lam nu η hlam hnu hη
    rw [coeff_schurPoly_eq_kostkaNumber (R := ℤ) (μ := mu)
      (h := degree_equivFunOnFinite_symm k hk), weightPartition_eq_tupleToPartition k hk]
    rfl
  · let k : Fin N → ℕ :=
      fun j => (shiftedDiff N (ofPartition lam) (ofPartition nu) η j).toNat
    have hk : ∑ j : Fin N, k j = b := sum_shiftedDiff_toNat lam nu η hlam hnu hη
    rw [coeff_schurPoly_eq_kostkaNumber (R := ℤ) (μ := mu)
      (h := degree_equivFunOnFinite_symm k hk), weightPartition_eq_tupleToPartition k hk]
    have hzero : kostkaNumber mu (tupleToPartition k hk) = 0 :=
      kostkaNumber_eq_zero_of_not_dominates hdom
    simp [hzero]
  · rfl

/-! ### Part 3: Worked example `c_{(5,3,2),(4,3,3)}^{(9,6,5)} = 1` -/

/-- The partition `(9, 6, 5)` of `20`. -/
def partition965 : (20 : ℕ).Partition :=
  Nat.Partition.ofSums 20 {9, 6, 5} (by decide)

/-- The parts multiset of `partition965` is `{9, 6, 5}`. -/
@[simp]
theorem partition965_parts : partition965.parts = {9, 6, 5} := by
  simp [partition965, Multiset.filter_eq_self]

/-- The sorted parts list of `partition965` is `[9, 6, 5]`. -/
theorem sort_parts_partition965 : partition965.parts.sort (· ≥ ·) = [9, 6, 5] := by
  rw [partition965_parts, Multiset.insert_eq_cons, Multiset.sort_cons _ _ _ (by simp),
    Multiset.insert_eq_cons, Multiset.sort_cons _ _ _ (by simp), Multiset.sort_singleton]

private theorem betaNumber_partition532 (j : Fin 3) :
    (ofPartition partition532).betaNumber 3 j =
      match j with | ⟨0, _⟩ => 7 | ⟨1, _⟩ => 4 | ⟨2, _⟩ => 2 := by
  rw [YoungDiagram.betaNumber_def, YoungDiagram.rowLen_ofPartition, sort_parts_partition532]
  fin_cases j <;> rfl

private theorem betaNumber_partition965 (j : Fin 3) :
    (ofPartition partition965).betaNumber 3 j =
      match j with | ⟨0, _⟩ => 11 | ⟨1, _⟩ => 7 | ⟨2, _⟩ => 5 := by
  rw [YoungDiagram.betaNumber_def, YoungDiagram.rowLen_ofPartition, sort_parts_partition965]
  fin_cases j <;> rfl

private theorem colLen_zero_partition532 : (ofPartition partition532).colLen 0 ≤ 3 := by
  rw [YoungDiagram.colLen_zero_ofPartition, partition532_parts]; decide

private theorem colLen_zero_partition433 : (ofPartition partition433).colLen 0 ≤ 3 := by
  rw [YoungDiagram.colLen_zero_ofPartition, partition433_parts]; decide

private theorem colLen_zero_partition965 : (ofPartition partition965).colLen 0 ≤ 3 := by
  rw [YoungDiagram.colLen_zero_ofPartition, partition965_parts]; decide

private theorem not_dominates_433_of_rowLen_zero_ge_five {ξ : (10 : ℕ).Partition}
    (hmax : 5 ≤ (ofPartition ξ).rowLen 0) :
    ¬ partition433.Dominates ξ := by
  rw [Nat.Partition.dominates_iff]
  intro hdom
  have h1 := hdom 1
  rw [sort_parts_partition433] at h1
  have hsum1 : ((ξ.parts.sort (· ≥ ·)).take 1).sum = (ofPartition ξ).rowLen 0 := by
    rw [← YoungDiagram.rowLens_ofPartition_eq_sort_parts,
      YoungDiagram.sum_take_rowLens_eq_card_filter_fst,
      ← YoungDiagram.sum_range_rowLen_eq_card_filter_fst, Finset.sum_range_one]
  rw [hsum1] at h1
  have h4 : ([4, 3, 3].take 1).sum = 4 := rfl
  rw [h4] at h1
  omega

/-- Worked example: for `λ = (5, 3, 2)`, `μ = (4, 3, 3)`, and `ν = (9, 6, 5)`, the
Littlewood–Richardson coefficient is `c_{λ μ}^ν = 1`. -/
theorem littlewoodRichardsonCoeff_532_433_965 :
    littlewoodRichardsonCoeff partition532 partition433 partition965 = 1 := by
  have hcor := corollary1_lrCoeff_eq_signed_sum_kostka 3 partition532 partition433 partition965
    colLen_zero_partition532 colLen_zero_partition433 colLen_zero_partition965
  have hsingle :
      ∑ η : Equiv.Perm (Fin 3),
          (if hη : shiftedDiffNonneg 3 (ofPartition partition532) (ofPartition partition965) η then
            if partition433.Dominates
                (sortedDiffPartition 3 partition532 partition965 η
                  colLen_zero_partition532 colLen_zero_partition965 hη) then
              (Equiv.Perm.sign η : ℤ) *
                (kostkaNumber partition433
                  (sortedDiffPartition 3 partition532 partition965 η
                    colLen_zero_partition532 colLen_zero_partition965 hη) : ℤ)
            else 0
          else 0) = 1 := by
    rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin 3))]
    · have h1_nonneg :
          shiftedDiffNonneg 3 (ofPartition partition532) (ofPartition partition965) 1 := by
        intro j
        rw [shiftedDiff_apply, Equiv.Perm.one_apply, betaNumber_partition532,
          betaNumber_partition965]
        fin_cases j <;> decide
      have h1_part :
          sortedDiffPartition 3 partition532 partition965 1
              colLen_zero_partition532 colLen_zero_partition965 h1_nonneg = partition433 := by
        apply YoungDiagram.ofPartition_injective
        rw [sortedDiffPartition, ofPartition_tupleToPartition,
          ← YoungDiagram.ofRowLensFin_rowLen (ofPartition partition433) colLen_zero_partition433]
        congr 1
        let f : Fin 3 → ℕ := fun j => (ofPartition partition433).rowLen j
        have hfn : (fun j : Fin 3 =>
            (shiftedDiff 3 (ofPartition partition532) (ofPartition partition965) 1 j).toNat) =
              f := by
          funext j
          dsimp only [f]
          rw [shiftedDiff_apply, Equiv.Perm.one_apply, betaNumber_partition532,
            betaNumber_partition965, YoungDiagram.rowLen_ofPartition, sort_parts_partition433]
          fin_cases j <;> rfl
        rw [hfn]
        exact antitone_eq_of_comp_perm
          (Tuple.antitone_sortDesc f)
          (fun _ _ hij => (ofPartition partition433).rowLen_anti _ _ hij)
          (Tuple.sortDesc f).symm
          (by funext i; dsimp only [Function.comp_apply]; rw [Equiv.apply_symm_apply])
      split_ifs with hdom
      · rw [h1_part, Equiv.Perm.sign_one, kostkaNumber_self]; norm_num
      · rw [h1_part] at hdom; exact absurd (Nat.Partition.dominates_refl _) hdom
    · intro η _ hne
      split_ifs with hη hdom
      · exfalso
        have h5 : ∃ j : Fin 3,
            5 ≤ (shiftedDiff 3 (ofPartition partition532)
              (ofPartition partition965) η j).toNat := by
          have h0_lt := (η 0).isLt
          have h1_lt := (η 1).isLt
          have h2_lt := (η 2).isLt
          have h01 : η 0 ≠ η 1 := fun h => absurd (η.injective h) (by decide)
          have h02 : η 0 ≠ η 2 := fun h => absurd (η.injective h) (by decide)
          have h12 : η 1 ≠ η 2 := fun h => absurd (η.injective h) (by decide)
          have hη0_ne2 : η 0 ≠ 2 := by
            intro h02'
            have hge := hη 0
            rw [shiftedDiff_apply, h02', betaNumber_partition532,
              betaNumber_partition965] at hge
            simp only at hge
            omega
          by_cases hη0 : η 0 = 0
          · have hη1 : η 1 = 2 := by
              by_contra h1ne2
              have h1eq1 : η 1 = 1 := by
                have hne0 : (η 1 : ℕ) ≠ 0 := fun h => h01 (by rw [hη0]; exact Fin.ext h.symm)
                have hne2 : (η 1 : ℕ) ≠ 2 := fun h => h1ne2 (Fin.ext h)
                exact Fin.ext (by omega)
              have h2eq2 : η 2 = 2 := by
                have hne0 : (η 2 : ℕ) ≠ 0 := fun h => h02 (by rw [hη0]; exact Fin.ext h.symm)
                have hne1 : (η 2 : ℕ) ≠ 1 := fun h => h12 (by rw [h1eq1]; exact Fin.ext h.symm)
                exact Fin.ext (by omega)
              apply hne
              exact Equiv.Perm.ext fun j => by
                fin_cases j
                · exact hη0
                · exact h1eq1
                · exact h2eq2
            have hη2 : η 2 = 1 := by
              have hne0 : (η 2 : ℕ) ≠ 0 := fun h => h02 (by rw [hη0]; exact Fin.ext h.symm)
              have hne2 : (η 2 : ℕ) ≠ 2 := fun h => h12 (by rw [hη1]; exact Fin.ext h.symm)
              exact Fin.ext (by omega)
            refine ⟨2, ?_⟩
            rw [shiftedDiff_apply, hη2, betaNumber_partition532, betaNumber_partition965]
            decide
          · have hη0_eq1 : η 0 = 1 := by
              have hne0 : (η 0 : ℕ) ≠ 0 := fun h => hη0 (Fin.ext h)
              have hne2 : (η 0 : ℕ) ≠ 2 := fun h => hη0_ne2 (Fin.ext h)
              exact Fin.ext (by omega)
            by_cases hη1 : η 1 = 0
            · refine ⟨1, ?_⟩
              rw [shiftedDiff_apply, hη1, betaNumber_partition532, betaNumber_partition965]
              decide
            · have hη2 : η 2 = 0 := by
                have h1ne0 : (η 1 : ℕ) ≠ 0 := fun h => hη1 (Fin.ext h)
                have h1ne1 : (η 1 : ℕ) ≠ 1 :=
                  fun h => h01 (by rw [hη0_eq1]; exact Fin.ext h.symm)
                have h1eq2 : (η 1 : ℕ) = 2 := by omega
                have h2ne1 : (η 2 : ℕ) ≠ 1 :=
                  fun h => h02 (by rw [hη0_eq1]; exact Fin.ext h.symm)
                have h2ne2 : (η 2 : ℕ) ≠ 2 := fun h => h12 (Fin.ext (h1eq2.trans h.symm))
                exact Fin.ext (by omega)
              refine ⟨2, ?_⟩
              rw [shiftedDiff_apply, hη2, betaNumber_partition532, betaNumber_partition965]
              decide
        rcases h5 with ⟨j, hj⟩
        have hmax :
            5 ≤ (ofPartition (sortedDiffPartition 3 (b := 10) partition532 partition965 η
              colLen_zero_partition532 colLen_zero_partition965 hη)).rowLen 0 := by
          have hrow := rowLen_ofPartition_sortedDiffPartition 3 (b := 10) partition532
            partition965 η colLen_zero_partition532 colLen_zero_partition965 hη (0 : Fin 3)
          change 5 ≤ (ofPartition _).rowLen (0 : Fin 3)
          rw [hrow]
          let g : Fin 3 → ℕ := fun i =>
            (shiftedDiff 3 (ofPartition partition532) (ofPartition partition965) η i).toNat
          have hle : g j ≤ g (Tuple.sortDesc g (0 : Fin 3)) := by
            have h := Tuple.antitone_sortDesc g (Fin.zero_le ((Tuple.sortDesc g).symm j))
            change g (Tuple.sortDesc g ((Tuple.sortDesc g).symm j)) ≤ g (Tuple.sortDesc g 0) at h
            rwa [Equiv.apply_symm_apply] at h
          exact le_trans hj hle
        exact not_dominates_433_of_rowLen_zero_ge_five hmax hdom
      · rfl
      · rfl
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsingle] at hcor
  exact Int.ofNat.inj hcor

end Papers.arxiv_2211_10669
