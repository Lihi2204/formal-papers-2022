module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory J. Clark, Felipe Thomaz, Andrew
   Stephen, "On the Effect of Data Dimensionality on Eigenvector Centrality", arXiv:2201.12034,
   https://arxiv.org/abs/2201.12034. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_12034.HyperstarWindmill

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Windmill Spectrum and Asymptotic Chebyshev Centrality Supremum

Derives Estrada's exact principal eigenpair formula for the windmill clique-shadow
`∂* S(η, k) ≃ W(η, k - 1)`, proves that `chebyshevCentralityDist (hyperstar η k) k → 1 / 2 - 1 / k`
as `η → ∞`, defines `chebyshevDistSet k` and `chebyshevSup k` (`Δ_k`), establishes the upper bound
`chebyshevSup k ≤ 1 / 2` and lower bound `1 / 2 - 1 / k ≤ chebyshevSup k`, and proves
`lim_{k → ∞} Δ_k = 1 / 2` (`tendsto_chebyshevSup_atTop`) from Section 6 of Clark, Thomaz, and
Stephen, *"On the Effect of Data Dimensionality on Eigenvector Centrality"* (`arXiv:2201.12034v1`),
under standard Lean axioms.

## Main declarations

- `hyperstar_shadow_eigeneq_center`, `hyperstar_shadow_eigeneq_leaf`,
  `hyperstar_shadowSpectralRadius_gt`, `hyperstar_shadowSpectralRadius_eq`: Estrada's exact
  principal eigenvalue `λ = ((k - 2) + √((k - 2)^2 + 4 * η * (k - 1))) / 2` of `W(η, k - 1)`.
- `hyperstar_center_shadowPrincipalVec_sq`, `tendsto_hyperstar_center_shadowPrincipalVec_sq`,
  `hyperstar_leaf_principalEigenvec_pow`, `tendsto_hyperstar_chebyshevDist`: exact center weight
  and `η → ∞` Chebyshev distance limit `1 / 2 - 1 / k`.
- `chebyshevDistSet`, `chebyshevDistSet_def`, `chebyshevSup`, `chebyshevSup_def`,
  `mem_chebyshevDistSet_of_isConnected`, `chebyshevDistSet_nonempty`, `chebyshevDistSet_bddAbove`,
  `chebyshevSup_le_half`, `half_sub_inv_le_chebyshevSup`, `tendsto_chebyshevSup_atTop`:
  repaired supremum `Δ_k` and its `k → ∞` limit `1 / 2`.

## Source correspondence

Corresponds to the Estrada windmill calculation and the limit `\lim_{k \to \infty} \Delta_k = 1/2`
in Theorem  of `main.tex` (`arXiv:2201.12034v1`).

## Formalization Notes

In `main.tex`, `Δ_k` is written with `\max_{H \in \mathcal{H}(k)}` instead of `\sup`; see
`Papers.arxiv-2201.12034.HyperstarsAndWindmills` (`chebyshevSup_eq_half` and
`erratum_chebyshevMax_not_attained`) for the proof that `chebyshevSup k = 1 / 2` for all `k ≥ 3`
and that the maximum is never attained.
-/

@[expose] public section

open scoped Finset Matrix Topology
open Filter Hypergraph

namespace Papers.arxiv_2201_12034

/-! ### Section 6.2: Exact windmill eigenpair and hyperstar asymptotics -/

section WindmillEigenpair

/-- Shadow Perron eigenequation at `.center` for `hyperstar η k`. -/
theorem hyperstar_shadow_eigeneq_center {η k : ℕ} (hη : 1 ≤ η) (hk : 2 ≤ k) :
    (hyperstar η k).shadowSpectralRadius * (hyperstar η k).shadowPrincipalVec .center =
      ((η : ℝ) * ((k : ℝ) - 1)) *
        (hyperstar η k).shadowPrincipalVec (.leaf ⟨0, hη⟩ ⟨0, by omega⟩) := by
  let _ := hyperstarVert_nontrivial (η := η) (k := k) hη hk
  have heig := congrFun ((hyperstar η k).cooccurrenceMatrix_mulVec_shadowPrincipalVec
    (hyperstar_vertexSet η k) (hyperstar_isConnected hη hk)) .center
  change (∑ v : HyperstarVert η k,
      (hyperstar η k).cooccurrenceMatrix .center v * (hyperstar η k).shadowPrincipalVec v) =
    (hyperstar η k).shadowSpectralRadius * (hyperstar η k).shadowPrincipalVec .center at heig
  rw [sum_hyperstarVert, Hypergraph.cooccurrenceMatrix_apply_self, zero_mul, zero_add] at heig
  have hterm : ∀ (j : Fin η) (r : Fin (k - 1)),
      (hyperstar η k).cooccurrenceMatrix .center (.leaf j r) *
        (hyperstar η k).shadowPrincipalVec (.leaf j r) =
      (hyperstar η k).shadowPrincipalVec (.leaf ⟨0, hη⟩ ⟨0, by omega⟩) := fun j r ↦ by
    have hne : (HyperstarVert.center : HyperstarVert η k) ≠ .leaf j r := fun h ↦ by cases h
    rw [(hyperstar η k).cooccurrenceMatrix_apply_of_ne hne,
      hyperstar_pair_ncard_eq_one hne ((mem_hyperstarEdge_iff η k j _).mpr (Or.inl rfl))
        ((mem_hyperstarEdge_iff η k j _).mpr (Or.inr ⟨r, rfl⟩)),
      Nat.cast_one, one_mul, hyperstar_shadowPrincipalVec_leaf_eq hη hk j r]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at heig
  rw [← heig, Nat.cast_sub (by omega), Nat.cast_one]; ring

/-- Shadow Perron eigenequation at a leaf vertex for `hyperstar η k`. -/
theorem hyperstar_shadow_eigeneq_leaf {η k : ℕ} (hη : 1 ≤ η) (hk : 3 ≤ k) :
    (hyperstar η k).shadowSpectralRadius *
        (hyperstar η k).shadowPrincipalVec (.leaf ⟨0, hη⟩ ⟨0, by omega⟩) =
      (hyperstar η k).shadowPrincipalVec .center +
        ((k : ℝ) - 2) * (hyperstar η k).shadowPrincipalVec (.leaf ⟨0, hη⟩ ⟨0, by omega⟩) := by
  let _ := hyperstarVert_nontrivial (η := η) (k := k) hη (by omega)
  let j₀ : Fin η := ⟨0, hη⟩; let r₀ : Fin (k - 1) := ⟨0, by omega⟩
  have heig := congrFun ((hyperstar η k).cooccurrenceMatrix_mulVec_shadowPrincipalVec
    (hyperstar_vertexSet η k) (hyperstar_isConnected hη (by omega))) (.leaf j₀ r₀)
  change (∑ v : HyperstarVert η k,
      (hyperstar η k).cooccurrenceMatrix (.leaf j₀ r₀) v * (hyperstar η k).shadowPrincipalVec v) =
    (hyperstar η k).shadowSpectralRadius *
      (hyperstar η k).shadowPrincipalVec (.leaf j₀ r₀) at heig
  rw [sum_hyperstarVert] at heig
  have hcenter : (hyperstar η k).cooccurrenceMatrix (.leaf j₀ r₀) .center *
      (hyperstar η k).shadowPrincipalVec .center = (hyperstar η k).shadowPrincipalVec .center := by
    have hne : (HyperstarVert.leaf j₀ r₀ : HyperstarVert η k) ≠ .center := fun h ↦ by cases h
    rw [(hyperstar η k).cooccurrenceMatrix_apply_of_ne hne,
      hyperstar_pair_ncard_eq_one hne ((mem_hyperstarEdge_iff η k j₀ _).mpr (Or.inr ⟨r₀, rfl⟩))
        ((mem_hyperstarEdge_iff η k j₀ _).mpr (Or.inl rfl)), Nat.cast_one, one_mul]
  have hpetals : (∑ j : Fin η, ∑ r : Fin (k - 1),
      (hyperstar η k).cooccurrenceMatrix (.leaf j₀ r₀) (.leaf j r) *
        (hyperstar η k).shadowPrincipalVec (.leaf j r)) =
      ((k : ℝ) - 2) * (hyperstar η k).shadowPrincipalVec (.leaf j₀ r₀) := by
    rw [Finset.sum_eq_single j₀]
    · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r₀),
        Hypergraph.cooccurrenceMatrix_apply_self, zero_mul, zero_add]
      have hsame : ∀ r ∈ Finset.univ.erase r₀,
          (hyperstar η k).cooccurrenceMatrix (.leaf j₀ r₀) (.leaf j₀ r) *
            (hyperstar η k).shadowPrincipalVec (.leaf j₀ r) =
          (hyperstar η k).shadowPrincipalVec (.leaf j₀ r₀) := fun r hr ↦ by
        have hne : (HyperstarVert.leaf j₀ r₀ : HyperstarVert η k) ≠ .leaf j₀ r :=
          fun h ↦ (Finset.mem_erase.mp hr).1 (by cases h; rfl)
        rw [(hyperstar η k).cooccurrenceMatrix_apply_of_ne hne,
          hyperstar_pair_ncard_eq_one hne ((mem_hyperstarEdge_iff η k j₀ _).mpr (Or.inr ⟨r₀, rfl⟩))
            ((mem_hyperstarEdge_iff η k j₀ _).mpr (Or.inr ⟨r, rfl⟩)),
          Nat.cast_one, one_mul, hyperstar_shadowPrincipalVec_leaf_eq hη (by omega) j₀ r]
      rw [Finset.sum_congr rfl hsame, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ r₀), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.sub_sub, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one,
        one_add_one_eq_two]
    · intro j _ hj0; refine Finset.sum_eq_zero fun r _ ↦ ?_
      have hne : (HyperstarVert.leaf j₀ r₀ : HyperstarVert η k) ≠ .leaf j r :=
        fun h ↦ hj0 (by cases h; rfl)
      rw [(hyperstar η k).cooccurrenceMatrix_apply_of_ne hne]
      have hempty : {e ∈ E(hyperstar η k) |
          HyperstarVert.leaf j₀ r₀ ∈ e ∧ HyperstarVert.leaf j r ∈ e} = ∅ := by
        ext e; simp only [mem_hyperstar_edgeSet_iff, Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨j', rfl⟩, h1, h2⟩; rw [mem_hyperstarEdge_iff] at h1 h2
        rcases h1 with h1 | ⟨_, h1⟩ <;> [cases h1;
          rcases h2 with h2 | ⟨_, h2⟩ <;> [cases h2; (cases h1; cases h2; exact hj0 rfl)]]
      rw [hempty, Set.ncard_empty, Nat.cast_zero, zero_mul]
    · intro hj0; exact (hj0 (Finset.mem_univ j₀)).elim
  rw [hcenter, hpetals] at heig; exact heig.symm

/-- For `1 ≤ η` and `3 ≤ k`, the clique-shadow spectral radius `λ` of `hyperstar η k` satisfies
`(k : ℝ) - 2 < λ`. -/
theorem hyperstar_shadowSpectralRadius_gt {η k : ℕ} (hη : 1 ≤ η) (hk : 3 ≤ k) :
    (k : ℝ) - 2 < (hyperstar η k).shadowSpectralRadius := by
  let _ := hyperstarVert_nontrivial (η := η) (k := k) hη (by omega)
  have hConn := hyperstar_isConnected hη (by omega : 2 ≤ k)
  have hx_l := (hyperstar η k).shadowPrincipalVec_pos (hyperstar_vertexSet η k) hConn
    (.leaf ⟨0, hη⟩ ⟨0, by omega⟩)
  have hx_c := (hyperstar η k).shadowPrincipalVec_pos (hyperstar_vertexSet η k) hConn .center
  have heq := hyperstar_shadow_eigeneq_leaf hη hk
  have hpos : 0 < ((hyperstar η k).shadowSpectralRadius - ((k : ℝ) - 2)) *
      (hyperstar η k).shadowPrincipalVec (.leaf ⟨0, hη⟩ ⟨0, by omega⟩) := by linarith
  linarith [pos_of_mul_pos_left hpos hx_l.le]

/-- Estrada's exact eigenvalue formula for `W(η, k - 1)` / `∂* S(η, k)` (`1 ≤ η`, `3 ≤ k`):
`λ = ((k - 2) + √((k - 2)^2 + 4 * η * (k - 1))) / 2`. -/
theorem hyperstar_shadowSpectralRadius_eq {η k : ℕ} (hη : 1 ≤ η) (hk : 3 ≤ k) :
    (hyperstar η k).shadowSpectralRadius =
      (((k : ℝ) - 2) +
        Real.sqrt (((k : ℝ) - 2) ^ 2 + 4 * ((η : ℝ) * ((k : ℝ) - 1)))) / 2 := by
  let _ := hyperstarVert_nontrivial (η := η) (k := k) hη (by omega)
  let lam := (hyperstar η k).shadowSpectralRadius
  let x_c := (hyperstar η k).shadowPrincipalVec .center
  let x_l := (hyperstar η k).shadowPrincipalVec (.leaf ⟨0, hη⟩ ⟨0, by omega⟩)
  have hx_l : 0 < x_l := (hyperstar η k).shadowPrincipalVec_pos (hyperstar_vertexSet η k)
    (hyperstar_isConnected hη (by omega : 2 ≤ k)) _
  have h1' : lam * x_c = ((η : ℝ) * ((k : ℝ) - 1)) * x_l :=
    hyperstar_shadow_eigeneq_center hη (by omega : 2 ≤ k)
  have h2' : lam * x_l = x_c + ((k : ℝ) - 2) * x_l := hyperstar_shadow_eigeneq_leaf hη hk
  have hquad_mul : (lam ^ 2 - ((k : ℝ) - 2) * lam - (η : ℝ) * ((k : ℝ) - 1)) * x_l = 0 := by
    calc (lam ^ 2 - ((k : ℝ) - 2) * lam - (η : ℝ) * ((k : ℝ) - 1)) * x_l
        = (lam - ((k : ℝ) - 2)) * (lam * x_l) - ((η : ℝ) * ((k : ℝ) - 1)) * x_l := by ring
      _ = (lam - ((k : ℝ) - 2)) * (x_c + ((k : ℝ) - 2) * x_l) - lam * x_c := by rw [h2', ← h1']
      _ = ((k : ℝ) - 2) * (lam * x_l - x_c - ((k : ℝ) - 2) * x_l) := by ring
      _ = 0 := by rw [h2']; ring
  have hquad : lam ^ 2 - ((k : ℝ) - 2) * lam - (η : ℝ) * ((k : ℝ) - 1) = 0 :=
    (mul_eq_zero.mp hquad_mul).resolve_right hx_l.ne'
  have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk1 : (0 : ℝ) ≤ (k : ℝ) - 1 := by linarith
  set D : ℝ := ((k : ℝ) - 2) ^ 2 + 4 * ((η : ℝ) * ((k : ℝ) - 1))
  have hsq : (2 * lam - ((k : ℝ) - 2)) ^ 2 = (Real.sqrt D) ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]; linear_combination 4 * hquad
  have hgt := hyperstar_shadowSpectralRadius_gt hη hk
  linarith [(sq_eq_sq₀ (by linarith) (Real.sqrt_nonneg D)).mp hsq]

/-- Exact formula for the squared shadow centrality of `.center` in `hyperstar η k`:
`x .center ^ 2 = 1 / (1 + λ ^ 2 / (η * (k - 1)))`. -/
theorem hyperstar_center_shadowPrincipalVec_sq {η k : ℕ} (hη : 1 ≤ η) (hk : 3 ≤ k) :
    (hyperstar η k).shadowPrincipalVec .center ^ 2 =
      1 / (1 + (hyperstar η k).shadowSpectralRadius ^ 2 / ((η : ℝ) * ((k : ℝ) - 1))) := by
  let _ := hyperstarVert_nontrivial (η := η) (k := k) hη (by omega)
  set lam := (hyperstar η k).shadowSpectralRadius
  set x_c := (hyperstar η k).shadowPrincipalVec .center
  set x_l := (hyperstar η k).shadowPrincipalVec (.leaf ⟨0, hη⟩ ⟨0, by omega⟩)
  have hnorm := (hyperstar η k).shadowPrincipalVec_dotProduct_self
    (hyperstar_vertexSet η k) (hyperstar_isConnected hη (by omega : 2 ≤ k))
  change (∑ v : HyperstarVert η k,
      (hyperstar η k).shadowPrincipalVec v * (hyperstar η k).shadowPrincipalVec v) = 1 at hnorm
  rw [sum_hyperstarVert] at hnorm
  have hterm : ∀ (j : Fin η) (r : Fin (k - 1)),
      (hyperstar η k).shadowPrincipalVec (.leaf j r) *
        (hyperstar η k).shadowPrincipalVec (.leaf j r) = x_l ^ 2 := fun j r ↦ by
    rw [hyperstar_shadowPrincipalVec_leaf_eq hη (by omega) j r, sq]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hnorm
  rw [Nat.cast_sub (by omega), Nat.cast_one, ← sq] at hnorm
  have h1 := hyperstar_shadow_eigeneq_center hη (by omega : 2 ≤ k)
  have hη_ne : (η : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk1_ne : (k : ℝ) - 1 ≠ 0 := by linarith
  have hx_l_eq : x_l = lam * x_c / ((η : ℝ) * ((k : ℝ) - 1)) := by
    field_simp [hη_ne, hk1_ne]; linear_combination -h1
  have hnorm' : x_c ^ 2 * (1 + lam ^ 2 / ((η : ℝ) * ((k : ℝ) - 1))) = 1 := by
    rw [hx_l_eq] at hnorm; field_simp [hη_ne, hk1_ne] at hnorm ⊢; linarith
  exact eq_one_div_of_mul_eq_one_left hnorm'

/-- For any fixed `k ≥ 3`, the squared shadow centrality of `.center` in `hyperstar η k` converges
to `1 / 2` as `η → ∞`. -/
theorem tendsto_hyperstar_center_shadowPrincipalVec_sq {k : ℕ} (hk : 3 ≤ k) :
    Filter.Tendsto (fun η : ℕ ↦ (hyperstar η k).shadowPrincipalVec .center ^ 2)
      Filter.atTop (nhds (1 / 2)) := by
  have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  let b : ℝ := (k : ℝ) - 2; let m : ℝ := (k : ℝ) - 1
  have hm_pos : 0 < m := by dsimp [m]; linarith
  let lamFormula : ℕ → ℝ := fun η ↦ (b + Real.sqrt (b ^ 2 + 4 * ((η : ℝ) * m))) / 2
  have hdiv_tendsto : Filter.Tendsto (fun η : ℕ ↦ lamFormula η / (η : ℝ))
      Filter.atTop (nhds 0) := by
    have h1 := (tendsto_const_nhds (x := b)).div_atTop tendsto_natCast_atTop_atTop
    have h2 := (tendsto_const_nhds (x := b ^ 2)).div_atTop
      (tendsto_pow_atTop (by decide : 2 ≠ 0) |>.comp tendsto_natCast_atTop_atTop)
    have h3 := (tendsto_const_nhds (x := 4 * m)).div_atTop tendsto_natCast_atTop_atTop
    have hsum : Filter.Tendsto (fun η : ℕ ↦ b ^ 2 / (η : ℝ) ^ 2 + (4 * m) / (η : ℝ))
        Filter.atTop (nhds 0) := by simpa using h2.add h3
    have hsqrt : Filter.Tendsto
        (fun η : ℕ ↦ Real.sqrt (b ^ 2 / (η : ℝ) ^ 2 + (4 * m) / (η : ℝ)))
        Filter.atTop (nhds 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp hsum
    have hcomb : Filter.Tendsto
        (fun η : ℕ ↦ (b / (η : ℝ) +
          Real.sqrt (b ^ 2 / (η : ℝ) ^ 2 + (4 * m) / (η : ℝ))) / 2)
        Filter.atTop (nhds 0) := by simpa using (h1.add hsqrt).div_const 2
    refine hcomb.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with η hη
    have hη_pos : (0 : ℝ) < (η : ℝ) := Nat.cast_pos.mpr (by omega)
    have harg : b ^ 2 / (η : ℝ) ^ 2 + (4 * m) / (η : ℝ) =
        (b ^ 2 + 4 * ((η : ℝ) * m)) / (η : ℝ) ^ 2 := by field_simp [hη_pos.ne']
    rw [harg, Real.sqrt_div (by positivity), Real.sqrt_sq hη_pos.le]; dsimp [lamFormula]; ring
  have hquad_tendsto : Filter.Tendsto
      (fun η : ℕ ↦ 1 / (1 + (lamFormula η) ^ 2 / ((η : ℝ) * m)))
      Filter.atTop (nhds (1 / 2)) := by
    have hratio : Filter.Tendsto (fun η : ℕ ↦ 1 + (b / m) * (lamFormula η / (η : ℝ)))
        Filter.atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_const_nhds.mul hdiv_tendsto)
    have hratio2 : Filter.Tendsto
        (fun η : ℕ ↦ 1 + (1 + (b / m) * (lamFormula η / (η : ℝ)))) Filter.atTop (nhds 2) := by
      simpa [one_add_one_eq_two] using (tendsto_const_nhds (x := (1 : ℝ))).add hratio
    have hfin := (tendsto_const_nhds (x := (1 : ℝ))).div hratio2 two_ne_zero
    refine hfin.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with η hη
    have hη_ne : (η : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hD_nonneg : 0 ≤ b ^ 2 + 4 * ((η : ℝ) * m) := by positivity
    have hlam_sq : (lamFormula η) ^ 2 = b * lamFormula η + (η : ℝ) * m := by
      dsimp [lamFormula]
      calc ((b + Real.sqrt (b ^ 2 + 4 * ((η : ℝ) * m))) / 2) ^ 2
          = (b ^ 2 + 2 * b * Real.sqrt (b ^ 2 + 4 * ((η : ℝ) * m)) +
              (Real.sqrt (b ^ 2 + 4 * ((η : ℝ) * m))) ^ 2) / 4 := by ring
        _ = b * ((b + Real.sqrt (b ^ 2 + 4 * ((η : ℝ) * m))) / 2) + (η : ℝ) * m := by
            rw [Real.sq_sqrt hD_nonneg]; ring
    dsimp only [Pi.div_apply]; rw [hlam_sq]; field_simp [hη_ne, hm_pos.ne']; ring
  refine hquad_tendsto.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with η hη
  rw [hyperstar_center_shadowPrincipalVec_sq hη hk, hyperstar_shadowSpectralRadius_eq hη hk]

/-- For `1 ≤ η` and `3 ≤ k`, the hypergraph principal eigenvector entry at any leaf satisfies
`y (.leaf j r) ^ k = 1 / (η * k)`. -/
theorem hyperstar_leaf_principalEigenvec_pow {η k : ℕ} (hη : 1 ≤ η) (hk : 3 ≤ k)
    (j : Fin η) (r : Fin (k - 1)) :
    (hyperstar η k).principalEigenvec k (.leaf j r) ^ k = 1 / ((η : ℝ) * (k : ℝ)) := by
  let _ := hyperstarVert_nontrivial (η := η) (k := k) hη (by omega)
  have hsum := ((hyperstar η k).principalEigenvec_mem_unitSphereNonneg (by omega : 2 ≤ k)).2
  rw [sum_hyperstarVert, hyperstar_center_principalEigenvec_pow hη (by omega : 2 ≤ k)] at hsum
  set y_l : ℝ := (hyperstar η k).principalEigenvec k (.leaf ⟨0, hη⟩ ⟨0, by omega⟩)
  have hterm : ∀ (j' : Fin η) (r' : Fin (k - 1)),
      (hyperstar η k).principalEigenvec k (.leaf j' r') ^ k = y_l ^ k := fun j' r' ↦
    congrArg (· ^ k) (hyperstar_principalEigenvec_leaf_eq hη (by omega) j' r')
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  rw [Nat.cast_sub (by omega), Nat.cast_one] at hsum
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk1_ne : (k : ℝ) - 1 ≠ 0 := by linarith
  rw [hyperstar_principalEigenvec_leaf_eq hη (by omega) j r]
  have hprod : ((k : ℝ) * (η : ℝ) * y_l ^ k) * ((k : ℝ) - 1) = 1 * ((k : ℝ) - 1) := by
    field_simp [hk_ne] at hsum; linear_combination hsum
  exact eq_one_div_of_mul_eq_one_right (by linear_combination mul_right_cancel₀ hk1_ne hprod)

/-- For any fixed `k ≥ 3`, the Chebyshev centrality distance of `hyperstar η k` converges to
`1 / 2 - 1 / (k : ℝ)` as `η → ∞`. -/
theorem tendsto_hyperstar_chebyshevDist {k : ℕ} (hk : 3 ≤ k) :
    Filter.Tendsto (fun η : ℕ ↦ (hyperstar η k).chebyshevCentralityDist k)
      Filter.atTop (nhds (1 / 2 - 1 / (k : ℝ))) := by
  have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hpos_lim : 0 < 1 / 2 - 1 / (k : ℝ) := by
    have : 1 / (k : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hk3
    linarith
  have hcenter_abs : Filter.Tendsto
      (fun η : ℕ ↦ |(hyperstar η k).principalEigenvec k .center ^ k -
        (hyperstar η k).shadowPrincipalVec .center ^ 2|)
      Filter.atTop (nhds (1 / 2 - 1 / (k : ℝ))) := by
    have habs : Filter.Tendsto
        (fun η : ℕ ↦ |1 / (k : ℝ) - (hyperstar η k).shadowPrincipalVec .center ^ 2|)
        Filter.atTop (nhds |1 / (k : ℝ) - 1 / 2|) :=
      continuous_abs.continuousAt.tendsto.comp
        (tendsto_const_nhds.sub (tendsto_hyperstar_center_shadowPrincipalVec_sq hk))
    rw [abs_of_neg (by linarith), neg_sub] at habs
    refine habs.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with η hη
    rw [hyperstar_center_principalEigenvec_pow hη (by omega : 2 ≤ k)]
  have hev_center : ∀ᶠ η : ℕ in Filter.atTop,
      (1 : ℝ) / (η : ℝ) ≤ |(hyperstar η k).principalEigenvec k .center ^ k -
        (hyperstar η k).shadowPrincipalVec .center ^ 2| := by
    have hdiff := hcenter_abs.sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    rw [sub_zero] at hdiff
    filter_upwards [hdiff.eventually (lt_mem_nhds hpos_lim)] with η hη; linarith
  refine hcenter_abs.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1, hev_center] with η hη hle_c
  let _ := hyperstarVert_nontrivial (η := η) (k := k) hη (by omega)
  have hConn := hyperstar_isConnected hη (by omega : 2 ≤ k)
  rw [Hypergraph.chebyshevCentralityDist_def]
  refine le_antisymm
    (Finset.le_sup' (fun v : HyperstarVert η k ↦
      |(hyperstar η k).principalEigenvec k v ^ k - (hyperstar η k).shadowPrincipalVec v ^ 2|)
      (Finset.mem_univ (HyperstarVert.center : HyperstarVert η k)))
    (Finset.sup'_le _ _ fun v _ ↦ ?_)
  cases v with
  | center => exact le_rfl
  | leaf j r =>
    have hη_pos : (0 : ℝ) < (η : ℝ) := Nat.cast_pos.mpr (by omega)
    have hy_le : (hyperstar η k).principalEigenvec k (.leaf j r) ^ k ≤ 1 / (η : ℝ) := by
      rw [hyperstar_leaf_principalEigenvec_pow hη hk j r]
      exact one_div_le_one_div_of_le hη_pos (le_mul_of_one_le_right hη_pos.le (by linarith))
    have hy_nonneg : 0 ≤ (hyperstar η k).principalEigenvec k (.leaf j r) ^ k :=
      pow_nonneg ((hyperstar η k).principalEigenvec_pos (by omega)
        (hyperstar_vertexSet η k) (hyperstar_isUniform (by omega)) hConn _).le k
    have hx_nonneg : 0 ≤ (hyperstar η k).shadowPrincipalVec (.leaf j r) ^ 2 := sq_nonneg _
    have hx_le : (hyperstar η k).shadowPrincipalVec (.leaf j r) ^ 2 ≤ 1 / (η : ℝ) := by
      have hnorm := (hyperstar η k).shadowPrincipalVec_dotProduct_self
        (hyperstar_vertexSet η k) hConn
      change (∑ u : HyperstarVert η k,
          (hyperstar η k).shadowPrincipalVec u * (hyperstar η k).shadowPrincipalVec u) = 1 at hnorm
      rw [sum_hyperstarVert] at hnorm
      have hterm : ∀ (j' : Fin η) (r' : Fin (k - 1)),
          (hyperstar η k).shadowPrincipalVec (.leaf j' r') *
            (hyperstar η k).shadowPrincipalVec (.leaf j' r') =
          (hyperstar η k).shadowPrincipalVec (.leaf j r) ^ 2 := fun j' r' ↦ by
        rw [hyperstar_shadowPrincipalVec_leaf_eq hη (by omega) j' r',
          hyperstar_shadowPrincipalVec_leaf_eq hη (by omega) j r, sq]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hnorm
      rw [Nat.cast_sub (by omega), Nat.cast_one] at hnorm
      have hc_nn : 0 ≤ (hyperstar η k).shadowPrincipalVec .center *
          (hyperstar η k).shadowPrincipalVec .center := mul_self_nonneg _
      have hηk1 : (η : ℝ) ≤ (η : ℝ) * ((k : ℝ) - 1) :=
        le_mul_of_one_le_right hη_pos.le (by linarith)
      exact (le_div_iff₀' hη_pos).mpr
        ((mul_le_mul_of_nonneg_right hηk1 hx_nonneg).trans (by linarith))
    exact ((abs_le.mpr ⟨by linarith, by linarith⟩).trans hle_c)

end WindmillEigenpair

/-! ### Section 6.3: Chebyshev distance supremum `Δ_k` and `k → ∞` limit -/

section ChebyshevSupremum

/-- Set of Chebyshev centrality distances realized by finite connected `k`-uniform hypergraphs
on `Fin n` (`2 ≤ n`). -/
noncomputable def chebyshevDistSet (k : ℕ) : Set ℝ :=
  { d : ℝ | ∃ (n : ℕ) (_ : 2 ≤ n) (H : Hypergraph (Fin n)),
    let _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    V(H) = Set.univ ∧ H.IsUniform k ∧ H.IsConnected ∧ d = H.chebyshevCentralityDist k }

lemma chebyshevDistSet_def (k : ℕ) : chebyshevDistSet k =
    { d : ℝ | ∃ (n : ℕ) (_ : 2 ≤ n) (H : Hypergraph (Fin n)),
      let _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
      V(H) = Set.univ ∧ H.IsUniform k ∧ H.IsConnected ∧ d = H.chebyshevCentralityDist k } := rfl

/-- Supremum `Δ_k` of Chebyshev centrality distances over all finite connected `k`-uniform
hypergraphs. -/
noncomputable def chebyshevSup (k : ℕ) : ℝ := sSup (chebyshevDistSet k)

lemma chebyshevSup_def (k : ℕ) : chebyshevSup k = sSup (chebyshevDistSet k) := rfl

/-- Any finite connected `k`-uniform hypergraph on `[Fintype V]` (`[Nontrivial V]`,
`V(H) = Set.univ`) has its Chebyshev centrality distance in `chebyshevDistSet k`. -/
theorem mem_chebyshevDistSet_of_isConnected {V : Type*} [Fintype V] [Nontrivial V]
    {k : ℕ} (hk : 2 ≤ k) {H : Hypergraph V} (hV : V(H) = Set.univ)
    (hU : H.IsUniform k) (hConn : H.IsConnected) :
    H.chebyshevCentralityDist k ∈ chebyshevDistSet k := by
  have hn : 2 ≤ Fintype.card V := Fintype.one_lt_card
  let _ : Nontrivial (Fin (Fintype.card V)) := Fin.nontrivial_iff_two_le.mpr hn
  obtain ⟨hV', hU', hConn', hdist⟩ :=
    chebyshevCentralityDist_congr (Fintype.equivFin V) hk hV hU hConn
  exact ⟨Fintype.card V, hn, mapEquiv (Fintype.equivFin V) H, hV', hU', hConn', hdist.symm⟩

theorem chebyshevDistSet_nonempty {k : ℕ} (hk : 2 ≤ k) : (chebyshevDistSet k).Nonempty := by
  let _ := hyperstarVert_nontrivial (η := 1) (k := k) le_rfl hk
  exact ⟨(hyperstar 1 k).chebyshevCentralityDist k,
    mem_chebyshevDistSet_of_isConnected hk (hyperstar_vertexSet 1 k)
      (hyperstar_isUniform hk) (hyperstar_isConnected le_rfl hk)⟩

theorem chebyshevDistSet_bddAbove {k : ℕ} (hk : 2 ≤ k) : BddAbove (chebyshevDistSet k) := by
  refine ⟨1 / 2, ?_⟩
  rintro d ⟨n, hn, H, hV, hU, hConn, rfl⟩
  let _ : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  exact H.chebyshevCentralityDist_le_half hk hV hU hConn

/-- Upper bound `Δ_k ≤ 1 / 2` for every `k ≥ 2`. -/
theorem chebyshevSup_le_half {k : ℕ} (hk : 2 ≤ k) : chebyshevSup k ≤ 1 / 2 :=
  csSup_le (chebyshevDistSet_nonempty hk) fun _ ⟨n, hn, H, hV, hU, hConn, hEq⟩ ↦ by
    let _ : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
    exact hEq ▸ H.chebyshevCentralityDist_le_half hk hV hU hConn

/-- Lower bound `1 / 2 - 1 / k ≤ Δ_k` for every `k ≥ 3` via `hyperstar η k` as `η → ∞`. -/
theorem half_sub_inv_le_chebyshevSup {k : ℕ} (hk : 3 ≤ k) :
    1 / 2 - 1 / (k : ℝ) ≤ chebyshevSup k := by
  have hle : ∀ᶠ η : ℕ in Filter.atTop,
      (hyperstar η k).chebyshevCentralityDist k ≤ chebyshevSup k := by
    filter_upwards [Filter.eventually_ge_atTop 1] with η hη
    let _ := hyperstarVert_nontrivial (η := η) (k := k) hη (by omega)
    exact le_csSup (chebyshevDistSet_bddAbove (by omega))
      (mem_chebyshevDistSet_of_isConnected (by omega) (hyperstar_vertexSet η k)
        (hyperstar_isUniform (by omega)) (hyperstar_isConnected hη (by omega)))
  exact le_of_tendsto (tendsto_hyperstar_chebyshevDist hk) hle

/-- Repaired Chebyshev supremum limit: `lim_{k → ∞} Δ_k = 1 / 2`. -/
theorem tendsto_chebyshevSup_atTop :
    Filter.Tendsto chebyshevSup Filter.atTop (nhds (1 / 2)) := by
  have h := (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub
    ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  have hlow : Filter.Tendsto (fun k : ℕ ↦ 1 / 2 - 1 / (k : ℝ)) Filter.atTop (nhds (1 / 2)) := by
    simpa using h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds
    (by filter_upwards [Filter.eventually_ge_atTop 3] with k hk
        exact half_sub_inv_le_chebyshevSup hk)
    (by filter_upwards [Filter.eventually_ge_atTop 2] with k hk
        exact chebyshevSup_le_half hk)

end ChebyshevSupremum

end Papers.arxiv_2201_12034
