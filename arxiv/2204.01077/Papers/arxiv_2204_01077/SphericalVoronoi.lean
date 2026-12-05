module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Herbert Edelsbrunner, Alexey Garber,
   Mohadese Ghafari, Teresa Heiss, Morteza Saghafian, Mathijs Wintraecken, "Brillouin Zones of
   Integer Lattices and Their Perturbations", arXiv:2204.01077,
   https://arxiv.org/abs/2204.01077, DOI: https://doi.org/10.1137/22m1489071. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_01077.Defs
public import Papers.arxiv_2204_01077.SphericalBrillouinComplex
public import Papers.arxiv_2204_01077.SphericalVoronoiPerturbation

/-!
# Spherical Order-$k$ Voronoi and Brillouin Tessellations (`arXiv:2204.01077`, §2.4 & §5.1)

Formalizes Section 2.4 (`prop:order-k_Voronoi_tessellation`, `cor:order-k_Brillouin_tessellation`)
together with the general-position perturbation chamber upper bound needed in Section 5.1:

1. `order_k_voronoi_tessellation`: exact counts `u_k = 2(k-1)(n-k)`, `w_k = 2k(n-k) - 2k`,
   `e_k = (6k-3)(n-k) - 3k`, and `r_k = (2k-1)(n-k) - (k-2)` (both in `ℕ` and `ℤ`) for
   `n ≥ 4` planar sites in crescent general position and `1 ≤ k ≤ n - 1`.
2. `order_k_brillouin_tessellation`: exact counts `(6k-6)(n-k) - 4` vertices,
   `(12k-12)(n-k) - 6` edges, and `(6k-6)(n-k)` regions for `2 ≤ k ≤ n - 1`, proved via
   Euler's formula on `SphericalBrillouinComplex`.
3. `order_one_brillouin_tessellation_erratum`: discloses that at `k = 1`, `Bri_1 = Vor_1` has
   `2n - 4` vertices, `3n - 6` edges, and `n ≥ 4` regions rather than `-4`, `-6`, and `0`.
4. `card_planar_brillouin_chambers_lt`: for arbitrary (possibly non-general-position) finite
   `A ⊆ ℝ²` (`4 ≤ A.card`) and `2 ≤ k ≤ A.card - 1`, any family of distinct nonempty planar
   order-$k$ Brillouin chambers has cardinality at most `(6k - 6)(n - k) < (6k - 6)n`.

## Main declarations

- `order_k_voronoi_tessellation`
- `order_k_brillouin_tessellation`, `order_one_brillouin_tessellation_erratum`
- `card_planar_brillouin_chambers_lt`

## Source correspondence

- `Brillouin_20240318.tex`, Section 2.4 (lines 399–445) and
  Section 5.1 (lines 843–868).

## Formalization Notes

- Corollary `cor:order-k_Brillouin_tessellation` states `1 ≤ k ≤ n - 1`, whereas at `k = 1`
  the formulas `(6k - 6)(n - k) - 4`, `(12k - 12)(n - k) - 6`, `(6k - 6)(n - k)` yield
  `-4`, `-6`, `0`, while `Bri_1 = Vor_1` has `2n - 4` vertices, `3n - 6` edges, and `n`
  regions (`order_one_brillouin_tessellation_erratum`).
-/

public section

open scoped Finset RealInnerProductSpace

namespace Papers.arxiv_2204_01077

/-! ### Proposition `prop:order-k_Voronoi_tessellation` -/

section VoronoiTessellation

/-- **Proposition (`prop:order-k_Voronoi_tessellation`)**: for `4 ≤ A.card` planar sites in
crescent general position and `1 ≤ k ≤ A.card - 1`, the spherical order-$k$ Voronoi tessellation
has `u_k = 2(k-1)(n-k)` old vertices, `w_k = 2k(n-k) - 2k` new vertices,
`e_k = (6k-3)(n-k) - 3k` edges, and `r_k = (2k-1)(n-k) + 2 - k` regions. -/
theorem order_k_voronoi_tessellation {k : ℕ}
    {A : Finset (EuclideanSpace ℝ (Fin 2))} (hA : 4 ≤ A.card)
    (hgp : EuclideanSpace.InCrescentGeneralPosition (A : Set (EuclideanSpace ℝ (Fin 2))))
    (hk1 : 1 ≤ k) (hkn : k ≤ A.card - 1) :
    (sphericalVoronoiOldVertices k A).card = 2 * (k - 1) * (A.card - k) ∧
    (sphericalVoronoiNewVertices k A).card = 2 * k * (A.card - k) - 2 * k ∧
    (sphericalVoronoiEdgePairs k A).card = (6 * k - 3) * (A.card - k) - 3 * k ∧
    (sphericalVoronoiRegions k A).card = (2 * k - 1) * (A.card - k) + 2 - k ∧
    ((sphericalVoronoiRegions k A).card : ℤ) =
      (2 * (k : ℤ) - 1) * ((A.card : ℤ) - k) - ((k : ℤ) - 2) := by
  have hu : (sphericalVoronoiOldVertices k A).card = 2 * (k - 1) * (A.card - k) := by
    rw [sphericalVoronoiOldVertices_def]
    split_ifs with hk2
    · rw [← sphericalVoronoiVertexCount_def, sphericalVoronoiVertexCount_eq (by omega) hgp]
      congr 1 <;> omega
    · have hk_eq : k = 1 := by omega
      subst hk_eq
      simp
  have hw : (sphericalVoronoiNewVertices k A).card = 2 * k * (A.card - k) - 2 * k := by
    rw [sphericalVoronoiNewVertices_def]
    by_cases hlt : k ≤ A.card - 2
    · rw [← sphericalVoronoiVertexCount_def, sphericalVoronoiVertexCount_eq (by omega) hgp]
      have h1 : k - 1 + 1 = k := by omega
      have h2 : A.card - (k - 1) - 2 = A.card - k - 1 := by omega
      rw [h1, h2, Nat.mul_sub_left_distrib, mul_one]
    · have hk_eq : k = A.card - 1 := by omega
      rw [sphericalVoronoiVertexSet_eq_empty_of_lt (by omega), Finset.card_empty]
      have hnk : A.card - k = 1 := by omega
      rw [hnk, mul_one, Nat.sub_self]
  have hv_sum : (sphericalVoronoiVertices k A).card =
      2 * (k - 1) * (A.card - k) + (2 * k * (A.card - k) - 2 * k) := by
    rw [card_sphericalVoronoiVertices, hu, hw]
  have htriv := two_mul_edges_eq_three_mul_vertices (k := k) hA hgp
  have he : (sphericalVoronoiEdgePairs k A).card = (6 * k - 3) * (A.card - k) - 3 * k := by
    have hnk1 : 1 ≤ A.card - k := by omega
    have h2k : 2 * k ≤ 2 * k * (A.card - k) := by nlinarith
    have h3k : 3 * k ≤ (6 * k - 3) * (A.card - k) := by
      have h3le : 3 * k ≤ (6 * k - 3) * 1 := by omega
      exact h3le.trans (Nat.mul_le_mul_left _ hnk1)
    rw [hv_sum] at htriv
    zify [hk1, hkn, h2k, h3k, show 3 ≤ 6 * k by omega, show k ≤ A.card by omega] at htriv ⊢
    linarith
  have heul := euler_sphericalVoronoi hA hgp hk1 hkn
  rw [hv_sum, he] at heul
  have hr_z : ((sphericalVoronoiRegions k A).card : ℤ) =
      (2 * (k : ℤ) - 1) * ((A.card : ℤ) - k) - ((k : ℤ) - 2) := by
    have hnk1 : 1 ≤ A.card - k := by omega
    have h2k : 2 * k ≤ 2 * k * (A.card - k) := by nlinarith
    have h3k : 3 * k ≤ (6 * k - 3) * (A.card - k) := by
      have h3le : 3 * k ≤ (6 * k - 3) * 1 := by omega
      exact h3le.trans (Nat.mul_le_mul_left _ hnk1)
    zify [hk1, hkn, h2k, h3k, show 3 ≤ 6 * k by omega, show k ≤ A.card by omega] at heul
    linarith
  have hr_n : (sphericalVoronoiRegions k A).card = (2 * k - 1) * (A.card - k) + 2 - k := by
    have hnk1 : 1 ≤ A.card - k := by omega
    have hk_le : k ≤ (2 * k - 1) * (A.card - k) + 2 := by
      have h1 : k ≤ (2 * k - 1) * 1 + 2 := by omega
      exact h1.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hnk1) 2)
    zify [hk1, hkn, hk_le, show 1 ≤ 2 * k by omega, show k ≤ A.card by omega]
    linarith
  exact ⟨hu, hw, he, hr_n, hr_z⟩

end VoronoiTessellation

/-! ### Corollary `cor:order-k_Brillouin_tessellation` and `k = 1` Erratum -/

section BrillouinTessellation

private lemma bri_vertices_nat_arith {k n : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n - 1) :
    2 * (k - 1 - 1) * (n - (k - 1)) +
        (2 * (k - 1) * (n - k) + (2 * k * (n - k) - 2 * k)) =
      (6 * k - 6) * (n - k) - 4 := by
  have hnk1 : 1 ≤ n - k := by omega
  have h2k : 2 * k ≤ 2 * k * (n - k) := by nlinarith
  have h4 : 4 ≤ (6 * k - 6) * (n - k) := by
    have h1 : 4 ≤ (6 * k - 6) * 1 := by omega
    exact h1.trans (Nat.mul_le_mul_left _ hnk1)
  rw [show k - 1 - 1 = k - 2 by omega, show n - (k - 1) = n - k + 1 by omega]
  zify [hk2, hkn, h2k, h4, show 1 ≤ k by omega, show 1 ≤ k - 1 by omega,
    show 6 ≤ 6 * k by omega, show k ≤ n by omega]
  ring

private lemma bri_edges_nat_arith {k n : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n - 1) :
    ((6 * (k - 1) - 3) * (n - (k - 1)) - 3 * (k - 1)) +
        ((6 * k - 3) * (n - k) - 3 * k) =
      (12 * k - 12) * (n - k) - 6 := by
  have hnk1 : 1 ≤ n - k := by omega
  have h3k_pred : 3 * (k - 1) ≤ (6 * (k - 1) - 3) * (n - k + 1) := by
    have h1 : 3 * (k - 1) ≤ (6 * (k - 1) - 3) * 1 := by omega
    exact h1.trans (Nat.mul_le_mul_left _ (by omega : 1 ≤ n - k + 1))
  have h3k : 3 * k ≤ (6 * k - 3) * (n - k) := by
    have h1 : 3 * k ≤ (6 * k - 3) * 1 := by omega
    exact h1.trans (Nat.mul_le_mul_left _ hnk1)
  have h6 : 6 ≤ (12 * k - 12) * (n - k) := by
    have h1 : 6 ≤ (12 * k - 12) * 1 := by omega
    exact h1.trans (Nat.mul_le_mul_left _ hnk1)
  rw [show n - (k - 1) = n - k + 1 by omega]
  zify [hk2, hkn, h3k_pred, h3k, h6, show 1 ≤ k by omega, show 1 ≤ k - 1 by omega,
    show 3 ≤ 6 * (k - 1) by omega, show 3 ≤ 6 * k by omega, show 12 ≤ 12 * k by omega,
    show k ≤ n by omega]
  ring

private lemma bri_regions_nat_arith {k n : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n - 1) :
    ((12 * k - 12) * (n - k) - 6) - ((6 * k - 6) * (n - k) - 4) + 2 =
      (6 * k - 6) * (n - k) := by
  have hnk1 : 1 ≤ n - k := by omega
  have h4 : 4 ≤ (6 * k - 6) * (n - k) := by
    have h1 : 4 ≤ (6 * k - 6) * 1 := by omega
    exact h1.trans (Nat.mul_le_mul_left _ hnk1)
  have h6 : 6 ≤ (12 * k - 12) * (n - k) := by
    have h1 : 6 ≤ (12 * k - 12) * 1 := by omega
    exact h1.trans (Nat.mul_le_mul_left _ hnk1)
  have hdouble : (12 * k - 12) * (n - k) = 2 * ((6 * k - 6) * (n - k)) := by
    rw [show 12 * k - 12 = 2 * (6 * k - 6) by omega, mul_assoc]
  have hle : (6 * k - 6) * (n - k) - 4 ≤ (12 * k - 12) * (n - k) - 6 := by omega
  zify [hk2, hkn, h4, h6, hle, show 6 ≤ 6 * k by omega, show 12 ≤ 12 * k by omega,
    show k ≤ n by omega]
  ring

/-- **Corollary (`cor:order-k_Brillouin_tessellation`)**: for `4 ≤ A.card` planar sites in
crescent general position and `2 ≤ k ≤ A.card - 1`, the spherical order-$k$ Brillouin tessellation
has `(6k - 6)(n - k) - 4` vertices, `(12k - 12)(n - k) - 6` edges, and `(6k - 6)(n - k)`
regions. -/
theorem order_k_brillouin_tessellation {k : ℕ}
    {A : Finset (EuclideanSpace ℝ (Fin 2))} (hA : 4 ≤ A.card)
    (hgp : EuclideanSpace.InCrescentGeneralPosition (A : Set (EuclideanSpace ℝ (Fin 2))))
    (hk2 : 2 ≤ k) (hkn : k ≤ A.card - 1) :
    (sphericalBrillouinVertices k A).card = (6 * k - 6) * (A.card - k) - 4 ∧
    (sphericalBrillouinEdgePairs k A).card = (12 * k - 12) * (A.card - k) - 6 ∧
    (sphericalBrillouinRegions k A).card = (6 * k - 6) * (A.card - k) := by
  have hvor₁ := order_k_voronoi_tessellation (k := k - 1) hA hgp (by omega) (by omega)
  have hvor₂ := order_k_voronoi_tessellation (k := k) hA hgp (by omega) hkn
  have hv_eq : sphericalBrillouinVertices k A =
      sphericalVoronoiOldVertices (k - 1) A ∪
        (sphericalVoronoiOldVertices k A ∪ sphericalVoronoiNewVertices k A) := by
    ext p
    simp only [mem_sphericalBrillouinVertices_iff, mem_sphericalVoronoiVertices_iff,
      Finset.mem_union, mem_sphericalVoronoiOldVertices_iff, mem_sphericalVoronoiNewVertices_iff]
    constructor
    · rintro ((⟨h3, h⟩ | h) | (⟨_, h⟩ | h))
      · exact Or.inl ⟨by omega, h⟩
      · exact Or.inr (Or.inl ⟨hk2, by simpa [show k - 1 - 1 = k - 2 by omega] using h⟩)
      · exact Or.inr (Or.inl ⟨hk2, h⟩)
      · exact Or.inr (Or.inr h)
    · rintro (⟨h3, h⟩ | ⟨_, h⟩ | h)
      · exact Or.inl (Or.inl ⟨by omega, h⟩)
      · exact Or.inr (Or.inl ⟨hk2, h⟩)
      · exact Or.inr (Or.inr h)
  have hdisj₁ : Disjoint (sphericalVoronoiOldVertices (k - 1) A)
      (sphericalVoronoiOldVertices k A ∪ sphericalVoronoiNewVertices k A) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rw [mem_sphericalVoronoiOldVertices_iff] at hp1
    rw [Finset.mem_union, mem_sphericalVoronoiOldVertices_iff,
      mem_sphericalVoronoiNewVertices_iff] at hp2
    rcases hp2 with ⟨_, hp⟩ | hp
    · exact Set.disjoint_left.1 (Finset.disjoint_coe.2
        (sphericalVoronoiVertexSet_disjoint_of_abs_lt_three (by omega) (by omega) (by omega)))
        hp1.2 hp
    · exact Set.disjoint_left.1 (Finset.disjoint_coe.2
        (sphericalVoronoiVertexSet_disjoint_of_abs_lt_three (by omega) (by omega) (by omega)))
        hp1.2 hp
  have hdisj₂ : Disjoint (sphericalVoronoiOldVertices k A) (sphericalVoronoiNewVertices k A) :=
    disjoint_sphericalVoronoiOld_new_Vertices k A
  have hv : (sphericalBrillouinVertices k A).card = (6 * k - 6) * (A.card - k) - 4 := by
    rw [hv_eq, Finset.card_union_of_disjoint hdisj₁, Finset.card_union_of_disjoint hdisj₂,
      hvor₁.1, hvor₂.1, hvor₂.2.1]
    exact bri_vertices_nat_arith hk2 hkn
  have he : (sphericalBrillouinEdgePairs k A).card = (12 * k - 12) * (A.card - k) - 6 := by
    rw [sphericalBrillouinEdgePairs_def,
      Finset.card_union_of_disjoint (disjoint_sphericalVoronoiEdgePairs_pred hk2 A),
      hvor₁.2.2.1, hvor₂.2.2.1]
    exact bri_edges_nat_arith hk2 hkn
  have hr : (sphericalBrillouinRegions k A).card = (6 * k - 6) * (A.card - k) := by
    rw [card_sphericalBrillouinRegions_eq hA hgp hk2 hkn, hv, he]
    exact bri_regions_nat_arith hk2 hkn
  exact ⟨hv, he, hr⟩

/-- **Erratum disclosure for `cor:order-k_Brillouin_tessellation` at `k = 1`**: for `k = 1`,
`Bri_1 = Vor_1` has `2n - 4` vertices, `3n - 6` edges, and `n ≥ 4` regions, whereas the text's
`k = 1` formula `(6k - 6)(n - k) - 4`, `(12k - 12)(n - k) - 6`, `(6k - 6)(n - k)` evaluates to
`-4`, `-6`, and `0`. -/
theorem order_one_brillouin_tessellation_erratum
    {A : Finset (EuclideanSpace ℝ (Fin 2))} (hA : 4 ≤ A.card)
    (hgp : EuclideanSpace.InCrescentGeneralPosition (A : Set (EuclideanSpace ℝ (Fin 2)))) :
    (sphericalBrillouinVertices 1 A).card = 2 * A.card - 4 ∧
    (sphericalBrillouinEdgePairs 1 A).card = 3 * A.card - 6 ∧
    (sphericalBrillouinRegions 1 A).card = A.card ∧
    (6 * (1 : ℤ) - 6) * ((A.card : ℤ) - 1) - 4 < 0 ∧
    (12 * (1 : ℤ) - 12) * ((A.card : ℤ) - 1) - 6 < 0 ∧
    (6 * (1 : ℤ) - 6) * ((A.card : ℤ) - 1) ≠ (A.card : ℤ) := by
  have hv1 : sphericalBrillouinVertices 1 A = sphericalVoronoiVertices 1 A := by
    ext p
    simp [mem_sphericalBrillouinVertices_iff, mem_sphericalVoronoiVertices_iff]
  have he1 : sphericalBrillouinEdgePairs 1 A = sphericalVoronoiEdgePairs 1 A := by
    ext sp
    simp [mem_sphericalBrillouinEdgePairs_iff, mem_sphericalVoronoiEdgePairs_iff]
  have hvor := order_k_voronoi_tessellation (k := 1) hA hgp le_rfl (by omega)
  have hv_card : (sphericalBrillouinVertices 1 A).card = 2 * A.card - 4 := by
    rw [hv1, card_sphericalVoronoiVertices, hvor.1, hvor.2.1]
    omega
  have he_card : (sphericalBrillouinEdgePairs 1 A).card = 3 * A.card - 6 := by
    rw [he1, hvor.2.2.1]
    omega
  have hr_card : (sphericalBrillouinRegions 1 A).card = A.card := by
    classical
    symm
    refine Finset.card_bij (fun a _ ↦ (∅, ({a} : Finset (EuclideanSpace ℝ (Fin 2)))))
      (fun a ha ↦ mem_sphericalBrillouinRegions_iff.2 ⟨Finset.mem_powersetCard.2
        ⟨Finset.empty_subset _, Finset.card_empty⟩,
        Finset.mem_powersetCard.2 ⟨Finset.singleton_subset_iff.2 ha, Finset.card_singleton a⟩,
        northernLift a, mem_sphericalVoronoiOpenCell_iff.2 ⟨northernLift_mem_sphere a, by simp⟩,
        mem_sphericalVoronoiOpenCell_iff.2 ⟨northernLift_mem_sphere a, fun q hq b hb ↦ by
          rw [Finset.mem_singleton.1 hq]
          rw [Finset.mem_sdiff, Finset.mem_singleton] at hb
          rw [inner_northernLift_siteLiftVec_lt_iff, dist_self]
          exact dist_pos.2 (Ne.symm hb.2)⟩⟩)
      (fun a₁ _ a₂ _ h ↦ Finset.singleton_injective (congrArg Prod.snd h))
      (fun qp hqp ↦ ?_)
    rcases mem_sphericalBrillouinRegions_iff.1 hqp with ⟨hQ₁, hQ₂, -⟩
    have hQ₁_eq : qp.1 = ∅ := Finset.card_eq_zero.1 (Finset.mem_powersetCard.1 hQ₁).2
    obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.1 (Finset.mem_powersetCard.1 hQ₂).2
    have haA : a ∈ A := (Finset.mem_powersetCard.1 hQ₂).1 (ha_eq ▸ Finset.mem_singleton_self a)
    exact ⟨a, haA, Prod.ext hQ₁_eq.symm ha_eq.symm⟩
  refine ⟨hv_card, he_card, hr_card, by omega, by omega, by omega⟩

end BrillouinTessellation

/-! ### General Non-GP Planar Brillouin Chamber Upper Bound -/

section PlanarChamberBound

/-- **General planar Brillouin chamber upper bound**: for *any* finite point set `A ⊆ ℝ²`
with `4 ≤ A.card` (without requiring general position) and `2 ≤ k ≤ A.card - 1`, any family `F`
of distinct pairs `(a, S)` realizing nonempty open order-$k$ Brillouin chambers
`openChamberOfCloserSet a A S` satisfies `F.card ≤ (6 * k - 6) * (A.card - k)` and strictly
`F.card < (6 * k - 6) * A.card`. -/
theorem card_planar_brillouin_chambers_lt {k : ℕ}
    {A : Finset (EuclideanSpace ℝ (Fin 2))} (hA : 4 ≤ A.card)
    (hk2 : 2 ≤ k) (hkn : k ≤ A.card - 1)
    (F : Finset (EuclideanSpace ℝ (Fin 2) × Finset (EuclideanSpace ℝ (Fin 2))))
    (hF : ∀ p ∈ F, p.1 ∈ A ∧ p.2 ⊆ A.erase p.1 ∧ p.2.card = k - 1 ∧
      (openChamberOfCloserSet p.1 (A : Set (EuclideanSpace ℝ (Fin 2)))
        (p.2 : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty) :
    F.card ≤ (6 * k - 6) * (A.card - k) ∧ F.card < (6 * k - 6) * A.card := by
  classical
  by_cases hF_ne : F.Nonempty
  · let x : EuclideanSpace ℝ (Fin 2) × Finset (EuclideanSpace ℝ (Fin 2)) →
        EuclideanSpace ℝ (Fin 2) := fun p ↦
      if hp : p ∈ F then Classical.choose (hF p hp).2.2.2 else 0
    have hx_mem : ∀ (p : EuclideanSpace ℝ (Fin 2) × Finset (EuclideanSpace ℝ (Fin 2)))
        (hp : p ∈ F),
        x p ∈ openChamberOfCloserSet p.1 (A : Set (EuclideanSpace ℝ (Fin 2)))
          (p.2 : Set (EuclideanSpace ℝ (Fin 2))) := fun p hp ↦ by
      dsimp [x]; rw [dite_eq_left hp]; exact Classical.choose_spec (hF p hp).2.2.2
    let gaps := (F ×ˢ A).filter fun pb ↦ pb.2 ≠ pb.1.1
    have hg_ne : gaps.Nonempty := by
      obtain ⟨p₀, hp₀⟩ := hF_ne
      have hcard_er : 0 < (A.erase p₀.1).card := by
        rw [Finset.card_erase_of_mem (hF p₀ hp₀).1]; omega
      obtain ⟨b₀, hb₀⟩ := Finset.card_pos.1 hcard_er
      exact ⟨(p₀, b₀), Finset.mem_filter.2
        ⟨Finset.mem_product.2 ⟨hp₀, Finset.erase_subset _ _ hb₀⟩,
          (Finset.mem_erase.1 hb₀).1⟩⟩
    let δ : ℝ := (gaps.inf' hg_ne fun pb ↦ |dist (x pb.1) pb.2 - dist (x pb.1) pb.1.1|) / 2
    have hδ : 0 < δ := by
      refine half_pos ((Finset.lt_inf'_iff hg_ne).2 fun pb hpb ↦ ?_)
      rw [Finset.mem_filter, Finset.mem_product] at hpb
      rcases hpb with ⟨⟨hpF, hbA⟩, hne⟩
      have hxc := mem_openChamberOfCloserSet_iff.1 (hx_mem pb.1 hpF)
      by_cases hbp : pb.2 ∈ pb.1.2
      · have hlt := hxc.1 pb.2 hbp
        exact abs_pos.2 (sub_ne_zero.2 hlt.ne)
      · have hlt := hxc.2 pb.2 ⟨⟨hbA, hne⟩, hbp⟩
        exact abs_pos.2 (sub_ne_zero.2 hlt.ne')
    obtain ⟨π, hπ_inj, hπ_dist, hπ_gp⟩ := exists_generalPosition_perturbation A hδ
    let A' := A.image π
    have hA'_card : A'.card = A.card := Finset.card_image_of_injective A hπ_inj
    have hgap_le : ∀ {p b}, p ∈ F → b ∈ A → b ≠ p.1 →
        2 * δ ≤ |dist (x p) b - dist (x p) p.1| := fun {p b} hpF hbA hne ↦ by
      have hpb : (p, b) ∈ gaps := Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hpF, hbA⟩, hne⟩
      have hle := Finset.inf'_le (fun pb : (EuclideanSpace ℝ (Fin 2) ×
          Finset (EuclideanSpace ℝ (Fin 2))) × EuclideanSpace ℝ (Fin 2) ↦
          |dist (x pb.1) pb.2 - dist (x pb.1) pb.1.1|) hpb
      dsimp [δ]; linarith
    have hlt_closer : ∀ {p q}, p ∈ F → q ∈ p.2 → dist (x p) (π q) < dist (x p) (π p.1) := by
      intro p q hpF hq
      have hq_er : q ∈ A.erase p.1 := (hF p hpF).2.1 hq
      have hqA : q ∈ A := Finset.erase_subset _ _ hq_er
      have hqp : q ≠ p.1 := (Finset.mem_erase.1 hq_er).1
      have hlt0 : dist (x p) q < dist (x p) p.1 :=
        (mem_openChamberOfCloserSet_iff.1 (hx_mem p hpF)).1 q hq
      have hgap := hgap_le hpF hqA hqp
      rw [abs_of_neg (sub_neg.2 hlt0)] at hgap
      have h1 : dist (x p) (π q) ≤ dist (x p) q + dist (π q) q := by
        rw [dist_comm (π q) q]; exact dist_triangle _ _ _
      have h2 : dist (x p) p.1 ≤ dist (x p) (π p.1) + dist (π p.1) p.1 := dist_triangle _ _ _
      linarith [hπ_dist q hqA, hπ_dist p.1 (hF p hpF).1]
    have hlt_farther : ∀ {p b}, p ∈ F → b ∈ A → b ≠ p.1 → b ∉ p.2 →
        dist (x p) (π p.1) < dist (x p) (π b) := by
      intro p b hpF hbA hbp hnb
      have hlt0 : dist (x p) p.1 < dist (x p) b :=
        (mem_openChamberOfCloserSet_iff.1 (hx_mem p hpF)).2 b ⟨⟨hbA, hbp⟩, hnb⟩
      have hgap := hgap_le hpF hbA hbp
      rw [abs_of_pos (sub_pos.2 hlt0)] at hgap
      have h1 : dist (x p) (π p.1) ≤ dist (x p) p.1 + dist (π p.1) p.1 := by
        rw [dist_comm (π p.1) p.1]; exact dist_triangle _ _ _
      have h2 : dist (x p) b ≤ dist (x p) (π b) + dist (π b) b := dist_triangle _ _ _
      linarith [hπ_dist p.1 (hF p hpF).1, hπ_dist b hbA]
    let Φ : EuclideanSpace ℝ (Fin 2) × Finset (EuclideanSpace ℝ (Fin 2)) →
        Finset (EuclideanSpace ℝ (Fin 2)) × Finset (EuclideanSpace ℝ (Fin 2)) :=
      fun p ↦ (p.2.image π, (insert p.1 p.2).image π)
    have hΦ_mem : ∀ p ∈ F, Φ p ∈ sphericalBrillouinRegions k A' := by
      intro p hpF
      rcases hF p hpF with ⟨hpA, hS_er, hSc, -⟩
      have hS_sub : p.2 ⊆ A := hS_er.trans (Finset.erase_subset _ _)
      have hp_not_S : p.1 ∉ p.2 := fun h ↦ (Finset.mem_erase.1 (hS_er h)).1 rfl
      refine mem_sphericalBrillouinRegions_iff.2 ⟨Finset.mem_powersetCard.2
        ⟨Finset.image_subset_image hS_sub, by rw [Finset.card_image_of_injective _ hπ_inj, hSc]⟩,
        Finset.mem_powersetCard.2 ⟨Finset.image_subset_image (Finset.insert_subset_iff.2
          ⟨hpA, hS_sub⟩), by rw [Finset.card_image_of_injective _ hπ_inj,
          Finset.card_insert_of_notMem hp_not_S, hSc]; omega⟩,
        northernLift (x p), ?_, ?_⟩
      · refine mem_sphericalVoronoiOpenCell_iff.2
          ⟨northernLift_mem_sphere (x p), fun q' hq' b' hb' ↦ ?_⟩
        obtain ⟨q, hqS, rfl⟩ := Finset.mem_image.1 hq'
        rw [Finset.mem_sdiff, Finset.mem_image] at hb'
        obtain ⟨b, hbA, rfl⟩ := hb'.1
        have hbS : b ∉ p.2 := fun h ↦ hb'.2 (Finset.mem_image_of_mem π h)
        rw [inner_northernLift_siteLiftVec_lt_iff]
        rcases eq_or_ne b p.1 with rfl | hbp
        · exact hlt_closer hpF hqS
        · exact (hlt_closer hpF hqS).trans (hlt_farther hpF hbA hbp hbS)
      · refine mem_sphericalVoronoiOpenCell_iff.2
          ⟨northernLift_mem_sphere (x p), fun q' hq' b' hb' ↦ ?_⟩
        obtain ⟨q, hq_ins, rfl⟩ := Finset.mem_image.1 hq'
        rw [Finset.mem_sdiff, Finset.mem_image] at hb'
        obtain ⟨b, hbA, rfl⟩ := hb'.1
        have hb_not_ins : b ∉ insert p.1 p.2 :=
          fun h ↦ hb'.2 (Finset.mem_image_of_mem π h)
        rw [Finset.mem_insert, not_or] at hb_not_ins
        rw [inner_northernLift_siteLiftVec_lt_iff]
        rcases Finset.mem_insert.1 hq_ins with rfl | hqS
        · exact hlt_farther hpF hbA hb_not_ins.1 hb_not_ins.2
        · exact (hlt_closer hpF hqS).trans (hlt_farther hpF hbA hb_not_ins.1 hb_not_ins.2)
    have hΦ_inj : Set.InjOn Φ (F : Set _) := by
      intro p₁ hp₁ p₂ hp₂ heq
      have hS_img : p₁.2.image π = p₂.2.image π := congrArg Prod.fst heq
      have hI_img : (insert p₁.1 p₁.2).image π = (insert p₂.1 p₂.2).image π :=
        congrArg Prod.snd heq
      have hS_eq : p₁.2 = p₂.2 := Finset.image_injective hπ_inj hS_img
      have hI_eq : insert p₁.1 p₁.2 = insert p₂.1 p₂.2 := Finset.image_injective hπ_inj hI_img
      have hp₁_not : p₁.1 ∉ p₁.2 := fun h ↦ (Finset.mem_erase.1 ((hF p₁ hp₁).2.1 h)).1 rfl
      have hmem : p₁.1 ∈ insert p₂.1 p₂.2 := hI_eq ▸ Finset.mem_insert_self p₁.1 p₁.2
      rw [Finset.mem_insert, ← hS_eq] at hmem
      exact Prod.ext (hmem.resolve_right hp₁_not) hS_eq
    have hle_reg : F.card ≤ (sphericalBrillouinRegions k A').card :=
      Finset.card_le_card_of_injOn Φ hΦ_mem hΦ_inj
    have hbri := order_k_brillouin_tessellation (k := k) (by omega : 4 ≤ A'.card) hπ_gp hk2
      (by omega : k ≤ A'.card - 1)
    rw [hbri.2.2, hA'_card] at hle_reg
    have hlt_mul : (6 * k - 6) * (A.card - k) < (6 * k - 6) * A.card :=
      Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    exact ⟨hle_reg, hle_reg.trans_lt hlt_mul⟩
  · rw [Finset.not_nonempty_iff_eq_empty.1 hF_ne, Finset.card_empty]
    exact ⟨Nat.zero_le _, mul_pos (by omega) (by omega)⟩

end PlanarChamberBound

end Papers.arxiv_2204_01077

end
