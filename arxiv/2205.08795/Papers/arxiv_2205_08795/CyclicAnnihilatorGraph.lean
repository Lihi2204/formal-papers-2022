module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rameez Raja, "Degenerations and order of
   graphs realized by finite abelian groups", arXiv:2205.08795 (v2),
   https://arxiv.org/abs/2205.08795. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_08795.AnnihilatorBase
public import Papers.arxiv_2205_08795.GroupDegeneration
public import Papers.arxiv_2205_08795.ThresholdLaplacian

import Mathlib.Data.ZMod.Units

/-!
# Group-Annihilator Graphs of Cyclic $p$-Groups: Orbits, Degenerations, and Spectra

Structural, homomorphic, and spectral theory of $\Gamma(\mathbb{Z}/p^n\mathbb{Z})$
(`groupAnnihilatorGraph`), linking `cyclicOrbit` and `cyclicOrbitExp` to vertex degrees, graph
automorphisms, group vs. graph homomorphisms, zero-preserving edge degenerations, thresholdness,
and Merris--Hammer--Kelmans Laplacian spectra, inside `namespace Papers.arxiv_2205_08795`.

## Main declarations

- **Orbits, split parts, degrees, and automorphisms**:
  `elemAnnihilator_eq_span_cyclicOrbitExp`, `elemAnnihilator_of_mem_cyclicOrbit`,
  `groupAnnihilatorGraph_adj_iff_cyclicOrbitExp`, `groupAnnihilatorGraph_adj_of_mem_cyclicOrbit`,
  `isIndepSet_cyclicOrbitExp_lt`, `isClique_cyclicOrbitExp_ge`,
  `degree_groupAnnihilatorGraph_of_lt`, `degree_groupAnnihilatorGraph_of_ge`,
  `cyclicOrbit_subset_autOrbit_groupAnnihilatorGraph`,
  `autOrbit_groupAnnihilatorGraph_eq_cyclicOrbit`,
  `forall_autOrbit_groupAnnihilatorGraph_eq_cyclicOrbit_iff`,
  `exists_aut_groupAnnihilatorGraph_four_one_eq_two`, `ncard_cyclicOrbit_self_and_totient_div`.
- **Group vs. graph homomorphisms & zero-preserving edge degenerations**:
  `injective_of_groupAnnihilatorGraph_hom`, `groupAnnihilatorGraph_hom_of_addMonoidHom_iff`,
  `injective_addMonoidHom_zmod_prime_pow_iff`, `toGroupAnnihilatorGraphHom`,
  `image_cyclicOrbit_subset_of_injective_addMonoidHom`,
  `exists_orbit_mapping_addMonoidHom_not_graphHom`,
  `exists_groupAnnihilatorGraph_hom_not_addMonoidHom`, `ZeroPreservingEdgeDegeneratesTo`,
  `zeroPreservingEdgeDegeneratesTo_def`, `zeroPreservingEdgeDegeneratesTo_iff`,
  `zeroPreservingEdgeDegeneratesTo_of_le`, `exists_injective_addMonoidHom_map_pair_iff`,
  `zeroPreservingEdgeDegeneratesTo_thirtyTwo_counterexample`,
  `not_zeroPreservingEdgeDegeneratesTo_eight_thirtyTwo`.
- **Thresholdness, conjugate degree diagrams, and Laplacian spectra**:
  `groupAnnihilatorGraph_eq_weightedThresholdGraph`, `isThresholdGraph_groupAnnihilatorGraph`,
  `isThresholdGraph_groupAnnihilatorGraph_of_addEquiv_zmod`,
  `rowLen_zero_transpose_degreeDiagram_groupAnnihilatorGraph`,
  `rowLen_transpose_degreeDiagram_groupAnnihilatorGraph`,
  `spectrum_lapMatrix_groupAnnihilatorGraph`, `spectrum_lapMatrix_groupAnnihilatorGraph_eq_iff`,
  `one_notMem_spectrum_lapMatrix_groupAnnihilatorGraph_two`,
  `two_notMem_spectrum_lapMatrix_groupAnnihilatorGraph_four`.

## Source correspondence

`Degenerations.tex` (`arXiv:2205.08795v2`):
- Section 2 (lines 215--238) & Example 5 (lines 253--261):
  `elemAnnihilator_eq_span_cyclicOrbitExp`, `elemAnnihilator_of_mem_cyclicOrbit`,
  `groupAnnihilatorGraph_adj_iff_cyclicOrbitExp`, `groupAnnihilatorGraph_adj_of_mem_cyclicOrbit`,
  `degree_groupAnnihilatorGraph_of_lt`, `degree_groupAnnihilatorGraph_of_ge`,
  `cyclicOrbit_subset_autOrbit_groupAnnihilatorGraph`,
  `autOrbit_groupAnnihilatorGraph_eq_cyclicOrbit`,
  `forall_autOrbit_groupAnnihilatorGraph_eq_cyclicOrbit_iff`,
  `exists_aut_groupAnnihilatorGraph_four_one_eq_two`, `ncard_cyclicOrbit_self_and_totient_div`.
- Section 3, Proposition 3.1 (`\label{prp1}`, lines 270--318) & Remark 3.1 (lines 320--326):
  `injective_of_groupAnnihilatorGraph_hom`, `groupAnnihilatorGraph_hom_of_addMonoidHom_iff`,
  `injective_addMonoidHom_zmod_prime_pow_iff`, `toGroupAnnihilatorGraphHom`,
  `image_cyclicOrbit_subset_of_injective_addMonoidHom`,
  `exists_orbit_mapping_addMonoidHom_not_graphHom`,
  `exists_groupAnnihilatorGraph_hom_not_addMonoidHom`.
- Section 3 (lines 331, 342, 389) & Theorem 7 (`\label{thm1}`, lines 335--392):
  `isIndepSet_cyclicOrbitExp_lt`, `isClique_cyclicOrbitExp_ge`, `ZeroPreservingEdgeDegeneratesTo`,
  `zeroPreservingEdgeDegeneratesTo_of_le`, `exists_injective_addMonoidHom_map_pair_iff`,
  `zeroPreservingEdgeDegeneratesTo_thirtyTwo_counterexample`,
  `not_zeroPreservingEdgeDegeneratesTo_eight_thirtyTwo`.
- Section 4, Theorem 8 (`\label{thm2}`, lines 424--426) & Theorem 9 (`\label{thm3}`,
  lines 469--491):
  `groupAnnihilatorGraph_eq_weightedThresholdGraph`, `isThresholdGraph_groupAnnihilatorGraph`,
  `isThresholdGraph_groupAnnihilatorGraph_of_addEquiv_zmod`,
  `rowLen_zero_transpose_degreeDiagram_groupAnnihilatorGraph`,
  `rowLen_transpose_degreeDiagram_groupAnnihilatorGraph`,
  `spectrum_lapMatrix_groupAnnihilatorGraph`, `spectrum_lapMatrix_groupAnnihilatorGraph_eq_iff`,
  `one_notMem_spectrum_lapMatrix_groupAnnihilatorGraph_two`,
  `two_notMem_spectrum_lapMatrix_groupAnnihilatorGraph_four`.

## Formalization Notes

- Section 2 (line 215): $\mathrm{Aut}(\Gamma(\mathbb{Z}/p^n\mathbb{Z}))$-orbits coincide with
  $\mathrm{Aut}(\mathbb{Z}/p^n\mathbb{Z})$-orbits ($n \ge 1$) iff
  $(p, n) \notin \{(2, 1), (2, 2)\}$ (`forall_autOrbit_groupAnnihilatorGraph_eq_cyclicOrbit_iff`,
  `exists_aut_groupAnnihilatorGraph_four_one_eq_two`). At $i = n$ ($n \ge 1$), line 229 states
  $|\mathcal{O}_{n, p^i}| = \varphi(p^n) / p^i$, whereas $|\mathcal{O}_{n, p^n}| = 1$ and
  $\varphi(p^n) / p^n = 0$ (`ncard_cyclicOrbit_self_and_totient_div`).
- Section 3 (`\label{prp1}`, lines 270--318): non-injective group homomorphisms cannot preserve
  edges of $\Gamma(G)$ (`injective_of_groupAnnihilatorGraph_hom`,
  `groupAnnihilatorGraph_hom_of_addMonoidHom_iff`,
  `exists_orbit_mapping_addMonoidHom_not_graphHom`).
- Section 3 (`\label{thm1}`, lines 335--392): sufficiency (`r ≤ r' ∧ s ≤ s'`) holds for edges
  (`zeroPreservingEdgeDegeneratesTo_of_le`), while necessity fails for general zero-preserving
  graph homomorphisms (`zeroPreservingEdgeDegeneratesTo_thirtyTwo_counterexample`), and on
  non-edge target pairs even $(r, s) = (r', s')$ fails
  (`not_zeroPreservingEdgeDegeneratesTo_eight_thirtyTwo`).
- Section 4 (`\label{thm3}`, lines 469--471): the Laplacian spectrum of
  $\Gamma(\mathbb{Z}/p^k\mathbb{Z})$ equals $\{0, 1, p, \dots, p^k\}$ iff
  $(p, k) \notin \{(2, 1), (2, 2)\}$ (`spectrum_lapMatrix_groupAnnihilatorGraph_eq_iff`,
  `one_notMem_spectrum_lapMatrix_groupAnnihilatorGraph_two`,
  `two_notMem_spectrum_lapMatrix_groupAnnihilatorGraph_four`).
-/

public section

namespace Papers.arxiv_2205_08795

open scoped BigOperators

/-! ### 1. Orbit-Valuation Bridge, Split Parts, Degrees, and Symmetric Action Orbits -/

section OrbitBridge

/-- For prime `p` and `a : ZMod (p ^ n)`, the element-annihilator ideal of `a` is generated by
`p ^ cyclicOrbitExp p n a`. -/
theorem elemAnnihilator_eq_span_cyclicOrbitExp {p n : ℕ} (hp : p.Prime) (a : ZMod (p ^ n)) :
    elemAnnihilator (ZMod (p ^ n)) a =
      Ideal.span {((p ^ cyclicOrbitExp p n a : ℕ) : ℤ)} := by
  obtain ⟨u, hu⟩ := mem_cyclicOrbit_iff.mp (mem_cyclicOrbit_cyclicOrbitExp hp a)
  simpa only [← hu] using elemAnnihilator_prime_pow_mul_unit hp (cyclicOrbitExp_le hp a) u

/-- For prime `p`, `i ≤ n`, and `a ∈ cyclicOrbit p n i`, the element-annihilator ideal of `a` is
generated by `p ^ i`. -/
theorem elemAnnihilator_of_mem_cyclicOrbit {p n i : ℕ} (hp : p.Prime) (hi : i ≤ n)
    {a : ZMod (p ^ n)} (ha : a ∈ cyclicOrbit p n i) :
    elemAnnihilator (ZMod (p ^ n)) a = Ideal.span {((p ^ i : ℕ) : ℤ)} := by
  rw [elemAnnihilator_eq_span_cyclicOrbitExp hp a,
    (mem_cyclicOrbit_iff_cyclicOrbitExp_eq hp hi).mp ha]

/-- Adjacency in `Γ(ℤ/p^nℤ)` characterized by `cyclicOrbitExp`: `u` and `v` are adjacent iff
`u ≠ v` and `n ≤ cyclicOrbitExp p n u + cyclicOrbitExp p n v`. -/
theorem groupAnnihilatorGraph_adj_iff_cyclicOrbitExp {p n : ℕ} (hp : p.Prime)
    {u v : ZMod (p ^ n)} :
    (groupAnnihilatorGraph (ZMod (p ^ n))).Adj u v ↔
      u ≠ v ∧ n ≤ cyclicOrbitExp p n u + cyclicOrbitExp p n v := by
  obtain ⟨a, ha⟩ := mem_cyclicOrbit_iff.mp (mem_cyclicOrbit_cyclicOrbitExp hp u)
  obtain ⟨b, hb⟩ := mem_cyclicOrbit_iff.mp (mem_cyclicOrbit_cyclicOrbitExp hp v)
  simpa only [← ha, ← hb] using groupAnnihilatorGraph_prime_pow_adj_of_units hp
    (cyclicOrbitExp_le hp u) (cyclicOrbitExp_le hp v) a b

/-- Adjacency in `Γ(ℤ/p^nℤ)` for elements of `cyclicOrbit p n i` and `cyclicOrbit p n j`. -/
theorem groupAnnihilatorGraph_adj_of_mem_cyclicOrbit {p n i j : ℕ} (hp : p.Prime)
    (hi : i ≤ n) (hj : j ≤ n) {u v : ZMod (p ^ n)}
    (hu : u ∈ cyclicOrbit p n i) (hv : v ∈ cyclicOrbit p n j) :
    (groupAnnihilatorGraph (ZMod (p ^ n))).Adj u v ↔ u ≠ v ∧ n ≤ i + j := by
  rw [groupAnnihilatorGraph_adj_iff_cyclicOrbitExp hp,
    (mem_cyclicOrbit_iff_cyclicOrbitExp_eq hp hi).mp hu,
    (mem_cyclicOrbit_iff_cyclicOrbitExp_eq hp hj).mp hv]

/-- The lower-valuation set `{x | 2 * cyclicOrbitExp p n x < n}` is independent in `Γ(ℤ/p^nℤ)`. -/
theorem isIndepSet_cyclicOrbitExp_lt {p n : ℕ} (hp : p.Prime) :
    (groupAnnihilatorGraph (ZMod (p ^ n))).IsIndepSet
      { x : ZMod (p ^ n) | 2 * cyclicOrbitExp p n x < n } := fun _ hx _ hy _ hadj ↦ by
  have := ((groupAnnihilatorGraph_adj_iff_cyclicOrbitExp hp).mp hadj).2
  simp only [Set.mem_ofPred_eq] at hx hy; omega

/-- The upper-valuation set `{x | n ≤ 2 * cyclicOrbitExp p n x}` is a clique in `Γ(ℤ/p^nℤ)`. -/
theorem isClique_cyclicOrbitExp_ge {p n : ℕ} (hp : p.Prime) :
    (groupAnnihilatorGraph (ZMod (p ^ n))).IsClique
      { x : ZMod (p ^ n) | n ≤ 2 * cyclicOrbitExp p n x } := fun _ hx _ hy hne ↦ by
  simp only [Set.mem_ofPred_eq] at hx hy
  exact (groupAnnihilatorGraph_adj_iff_cyclicOrbitExp hp).mpr ⟨hne, by omega⟩

private noncomputable def finPowEquivOrbitExpGe {p n i : ℕ} (hp : p.Prime) (hi : i ≤ n) :
    Fin (p ^ i) ≃ { y : ZMod (p ^ n) // n - i ≤ cyclicOrbitExp p n y } := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
  have hlt : ∀ c : Fin (p ^ i), c.val * p ^ (n - i) < p ^ n := fun c ↦
    (Nat.mul_lt_mul_of_pos_right c.isLt (Nat.pow_pos hp.pos)).trans_eq
      (by rw [← pow_add, Nat.add_sub_of_le hi])
  have hmem : ∀ c : Fin (p ^ i),
      n - i ≤ cyclicOrbitExp p n ((c.val * p ^ (n - i) : ℕ) : ZMod (p ^ n)) := fun c ↦ by
    by_cases hc : ((c.val * p ^ (n - i) : ℕ) : ZMod (p ^ n)) = 0
    · rw [hc, cyclicOrbitExp_zero]; omega
    · rw [cyclicOrbitExp_def, ite_eq_right hc, ZMod.val_natCast_of_lt (hlt c), Nat.padicValNat_def]
      exact (Nat.pow_dvd_iff_le_multiplicity hp.ne_one
        (fun h0 ↦ hc (by rw [h0, Nat.cast_zero]))).mp (dvd_mul_left _ _)
  refine Equiv.ofBijective (fun c ↦ ⟨((c.val * p ^ (n - i) : ℕ) : ZMod (p ^ n)), hmem c⟩) ⟨?_, ?_⟩
  · intro c₁ c₂ h
    have hval := congrArg (fun z : { y : ZMod (p ^ n) // _ } ↦ z.1.val) h
    simp only [ZMod.val_natCast_of_lt (hlt c₁), ZMod.val_natCast_of_lt (hlt c₂)] at hval
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right (Nat.pow_pos hp.pos) hval)
  · rintro ⟨y, hy⟩
    by_cases hy0 : y = 0
    · exact ⟨⟨0, Nat.pow_pos hp.pos⟩, Subtype.ext (by simp [hy0])⟩
    · have hval0 : y.val ≠ 0 := (ZMod.val_eq_zero y).not.mpr hy0
      rw [cyclicOrbitExp_def, ite_eq_right hy0, Nat.padicValNat_def] at hy
      obtain ⟨q, hq⟩ := (Nat.pow_dvd_iff_le_multiplicity hp.ne_one hval0).mpr hy
      have hq_lt : q < p ^ i := by
        by_contra! hge
        exact (Nat.not_le_of_lt (ZMod.val_lt y))
          (calc p ^ n = p ^ (n - i) * p ^ i := by rw [← pow_add, Nat.sub_add_cancel hi]
            _ ≤ p ^ (n - i) * q := Nat.mul_le_mul_left _ hge
            _ = y.val := hq.symm)
      exact ⟨⟨q, hq_lt⟩, Subtype.ext (by simp only [mul_comm q, ← hq, ZMod.natCast_zmod_val])⟩

private theorem card_filter_cyclicOrbitExp_ge {p n i : ℕ} [NeZero p] (hp : p.Prime) (hi : i ≤ n) :
    (Finset.univ.filter fun y : ZMod (p ^ n) ↦ n - i ≤ cyclicOrbitExp p n y).card = p ^ i := by
  rw [← Fintype.card_subtype, ← Fintype.card_congr (finPowEquivOrbitExpGe hp hi), Fintype.card_fin]

/-- Exact vertex degree in `Γ(ℤ/p^nℤ)` on the independent part: if `x ∈ cyclicOrbit p n i` with
`2 * i < n`, then `degree x = p ^ i`. -/
theorem degree_groupAnnihilatorGraph_of_lt {p n i : ℕ} [NeZero p] (hp : p.Prime)
    {x : ZMod (p ^ n)} (hx : x ∈ cyclicOrbit p n i) (hi : 2 * i < n) :
    (groupAnnihilatorGraph (ZMod (p ^ n))).degree x = p ^ i := by
  have hi_le : i ≤ n := by omega
  have hexp := (mem_cyclicOrbit_iff_cyclicOrbitExp_eq hp hi_le).mp hx
  rw [← SimpleGraph.card_neighborFinset_eq_degree, show
      (groupAnnihilatorGraph (ZMod (p ^ n))).neighborFinset x =
        Finset.univ.filter fun y : ZMod (p ^ n) ↦ n - i ≤ cyclicOrbitExp p n y by
    ext y; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, Finset.mem_univ, true_and,
      groupAnnihilatorGraph_adj_iff_cyclicOrbitExp hp, hexp]
    exact ⟨fun h ↦ by omega, fun h ↦ ⟨fun hxy ↦ by subst hxy; omega, by omega⟩⟩,
    card_filter_cyclicOrbitExp_ge hp hi_le]

/-- Exact vertex degree in `Γ(ℤ/p^nℤ)` on the complete part: if `x ∈ cyclicOrbit p n i` with
`i ≤ n` and `n ≤ 2 * i`, then `degree x = p ^ i - 1`. -/
theorem degree_groupAnnihilatorGraph_of_ge {p n i : ℕ} [NeZero p] (hp : p.Prime)
    {x : ZMod (p ^ n)} (hx : x ∈ cyclicOrbit p n i) (hi_le : i ≤ n) (hi_ge : n ≤ 2 * i) :
    (groupAnnihilatorGraph (ZMod (p ^ n))).degree x = p ^ i - 1 := by
  have hexp := (mem_cyclicOrbit_iff_cyclicOrbitExp_eq hp hi_le).mp hx
  have hx_mem : x ∈ Finset.univ.filter fun y : ZMod (p ^ n) ↦ n - i ≤ cyclicOrbitExp p n y := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hexp]; omega
  rw [← SimpleGraph.card_neighborFinset_eq_degree, show
      (groupAnnihilatorGraph (ZMod (p ^ n))).neighborFinset x =
        (Finset.univ.filter fun y : ZMod (p ^ n) ↦ n - i ≤ cyclicOrbitExp p n y).erase x by
    ext y; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase, Finset.mem_filter,
      Finset.mem_univ, true_and, groupAnnihilatorGraph_adj_iff_cyclicOrbitExp hp, hexp, ne_comm]
    exact and_congr_right fun _ ↦ by omega,
    Finset.card_erase_of_mem hx_mem, card_filter_cyclicOrbitExp_ge hp hi_le]

private theorem degree_groupAnnihilatorGraph_eq_ite {p n : ℕ} [NeZero p] (hp : p.Prime)
    (x : ZMod (p ^ n)) :
    (groupAnnihilatorGraph (ZMod (p ^ n))).degree x =
      if 2 * cyclicOrbitExp p n x < n then p ^ cyclicOrbitExp p n x
      else p ^ cyclicOrbitExp p n x - 1 := by
  split_ifs with hlt
  · exact degree_groupAnnihilatorGraph_of_lt hp (mem_cyclicOrbit_cyclicOrbitExp hp x) hlt
  · exact degree_groupAnnihilatorGraph_of_ge hp (mem_cyclicOrbit_cyclicOrbitExp hp x)
      (cyclicOrbitExp_le hp x) (Nat.le_of_not_lt hlt)

/-- Every `AddAut`-orbit `cyclicOrbit p n i` is contained in the `Aut(Γ(ℤ/p^nℤ))`-orbit of any of
its elements. -/
theorem cyclicOrbit_subset_autOrbit_groupAnnihilatorGraph {p n i : ℕ}
    {x : ZMod (p ^ n)} (hx : x ∈ cyclicOrbit p n i) :
    cyclicOrbit p n i ⊆
      { y : ZMod (p ^ n) |
        ∃ σ : groupAnnihilatorGraph (ZMod (p ^ n)) ≃g
            groupAnnihilatorGraph (ZMod (p ^ n)),
          σ x = y } := by
  intro y hy; rw [cyclicOrbit_eq_orbit_addAut] at hx hy
  obtain ⟨f, rfl⟩ := hx; obtain ⟨g, rfl⟩ := hy
  exact ⟨toGroupAnnihilatorGraphIso (f.symm.trans g), by
    rw [toGroupAnnihilatorGraphIso_apply]; simp⟩

private theorem degreeFormula_injOn {p n i j : ℕ} (hp : p.Prime) (h : 2 < p ∨ 3 ≤ n)
    (hi : i ≤ n) (hj : j ≤ n)
    (heq : (if 2 * i < n then p ^ i else p ^ i - 1) =
      (if 2 * j < n then p ^ j else p ^ j - 1)) : i = j := by
  wlog hij : i ≤ j generalizing i j
  · exact (this hj hi heq.symm (Nat.le_of_not_le hij)).symm
  rcases eq_or_lt_of_le hij with rfl | hlt
  · rfl
  exfalso
  have hp2 := hp.two_le; have hpow := Nat.pow_lt_pow_right hp.one_lt hlt
  have hpi_pos := Nat.one_le_pow i p hp.pos
  split_ifs at heq with hi_lt hj_lt
  · omega
  · have hmul : p * p ^ i ≤ p ^ j :=
      (pow_succ' p i).symm.le.trans (Nat.pow_le_pow_right hp.pos hlt)
    rcases h with hp3 | hn3
    · have := Nat.mul_le_mul_right (p ^ i) hp3; omega
    · have := Nat.mul_le_mul_right (p ^ i) hp2
      have hi0 : i = 0 := by
        by_contra hi0
        have : 2 ≤ p ^ i :=
          hp2.trans ((pow_one p).symm.le.trans (Nat.pow_le_pow_right hp.pos (by omega)))
        omega
      subst hi0
      have hj1 : j = 1 := by
        by_contra hj1
        have : 4 ≤ p ^ j := (by norm_num : 4 = 2 ^ 2).le.trans
          ((Nat.pow_le_pow_left hp2 2).trans (Nat.pow_le_pow_right hp.pos (by omega)))
        omega
      omega
  · omega
  · omega

/-- Whenever `2 < p ∨ 3 ≤ n`, the `Aut(Γ(ℤ/p^nℤ))`-orbit of `x ∈ cyclicOrbit p n i` coincides
with `cyclicOrbit p n i`. -/
theorem autOrbit_groupAnnihilatorGraph_eq_cyclicOrbit {p n i : ℕ} (hp : p.Prime)
    (h : 2 < p ∨ 3 ≤ n) (hi : i ≤ n) {x : ZMod (p ^ n)} (hx : x ∈ cyclicOrbit p n i) :
    { y : ZMod (p ^ n) |
      ∃ σ : groupAnnihilatorGraph (ZMod (p ^ n)) ≃g
          groupAnnihilatorGraph (ZMod (p ^ n)),
        σ x = y } = cyclicOrbit p n i := by
  have : NeZero p := ⟨hp.ne_zero⟩
  apply Set.Subset.antisymm _ (cyclicOrbit_subset_autOrbit_groupAnnihilatorGraph hx)
  rintro y ⟨σ, rfl⟩
  have hdeg : (groupAnnihilatorGraph (ZMod (p ^ n))).degree (σ x) =
      (groupAnnihilatorGraph (ZMod (p ^ n))).degree x := σ.degree_eq x
  rw [degree_groupAnnihilatorGraph_eq_ite hp (σ x),
    degree_groupAnnihilatorGraph_eq_ite hp x] at hdeg
  have hexp := degreeFormula_injOn hp h (cyclicOrbitExp_le hp (σ x)) (cyclicOrbitExp_le hp x) hdeg
  rw [(mem_cyclicOrbit_iff_cyclicOrbitExp_eq hp hi).mp hx] at hexp
  exact (mem_cyclicOrbit_iff_cyclicOrbitExp_eq hp hi).mpr hexp

private theorem adj_zmod_four_iff (a b : ZMod (2 ^ 2)) :
    (groupAnnihilatorGraph (ZMod (2 ^ 2))).Adj a b ↔
      a ≠ b ∧ (a = 0 ∨ b = 0) := by
  rw [groupAnnihilatorGraph_adj_iff_cyclicOrbitExp Nat.prime_two]
  refine and_congr_right fun hne ↦ ⟨fun hsum ↦ ?_, fun h0 ↦ ?_⟩
  · by_contra! h
    have := (cyclicOrbitExp_lt_iff_ne_zero Nat.prime_two).mpr h.1
    have := (cyclicOrbitExp_lt_iff_ne_zero Nat.prime_two).mpr h.2
    have ha_mem : a ∈ cyclicOrbit 2 2 1 :=
      (mem_cyclicOrbit_iff_cyclicOrbitExp_eq Nat.prime_two (by omega)).mpr (by omega)
    have hb_mem : b ∈ cyclicOrbit 2 2 1 :=
      (mem_cyclicOrbit_iff_cyclicOrbitExp_eq Nat.prime_two (by omega)).mpr (by omega)
    have hcard1 : Nat.card (cyclicOrbit 2 2 1) = 1 := by
      rw [card_cyclicOrbit Nat.prime_two (by omega)]; decide
    have : Subsingleton (cyclicOrbit 2 2 1) := Finite.card_le_one_iff_subsingleton.mp (by omega)
    exact hne (congrArg Subtype.val
      (Subsingleton.elim (⟨a, ha_mem⟩ : cyclicOrbit 2 2 1) ⟨b, hb_mem⟩))
  · rcases h0 with rfl | rfl <;> rw [cyclicOrbitExp_zero] <;> omega

/-- On `ℤ/4ℤ` (`p = 2, n = 2`), swapping `1` and `2` is a graph automorphism of `Γ(ℤ/4ℤ)`. -/
theorem exists_aut_groupAnnihilatorGraph_four_one_eq_two :
    ∃ σ : groupAnnihilatorGraph (ZMod (2 ^ 2)) ≃g
        groupAnnihilatorGraph (ZMod (2 ^ 2)),
      σ (1 : ZMod (2 ^ 2)) = (2 : ZMod (2 ^ 2)) := by
  let τ := Equiv.swap (1 : ZMod (2 ^ 2)) (2 : ZMod (2 ^ 2))
  have hτ0 : τ 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  have h0 : ∀ x : ZMod (2 ^ 2), τ x = 0 ↔ x = 0 := fun x ↦ by
    rw [← hτ0]; exact τ.injective.eq_iff
  refine ⟨⟨τ, fun {a b} ↦ ?_⟩, by simp [τ]⟩
  change (groupAnnihilatorGraph (ZMod (2 ^ 2))).Adj (τ a) (τ b) ↔
    (groupAnnihilatorGraph (ZMod (2 ^ 2))).Adj a b
  rw [adj_zmod_four_iff, adj_zmod_four_iff, τ.injective.ne_iff, h0 a, h0 b]

/-- All `Aut(Γ(ℤ/p^nℤ))`-orbits coincide with `cyclicOrbit p n i` (for prime `p` and `n ≥ 1`)
if and only if `¬ (p = 2 ∧ (n = 1 ∨ n = 2))`. -/
theorem forall_autOrbit_groupAnnihilatorGraph_eq_cyclicOrbit_iff {p n : ℕ} (hp : p.Prime)
    (hn : 1 ≤ n) :
    (∀ i ≤ n, ∀ x ∈ cyclicOrbit p n i,
      { y : ZMod (p ^ n) |
        ∃ σ : groupAnnihilatorGraph (ZMod (p ^ n)) ≃g
            groupAnnihilatorGraph (ZMod (p ^ n)),
          σ x = y } = cyclicOrbit p n i) ↔
      ¬ (p = 2 ∧ (n = 1 ∨ n = 2)) := by
  constructor
  · rintro hall ⟨rfl, rfl | rfl⟩
    · have hadj2 : ∀ a b : ZMod (2 ^ 1),
          (groupAnnihilatorGraph (ZMod (2 ^ 1))).Adj a b ↔ a ≠ b := fun a b ↦
        ⟨SimpleGraph.Adj.ne, fun hne ↦ by
          by_cases ha : a = 0
          · subst ha; exact zero_adj_groupAnnihilatorGraph hne.symm
          · have hb : b = 0 := by
              have ha1 : a = 1 := by fin_cases a <;> first | exact absurd rfl ha | rfl
              fin_cases b <;> first | rfl | exact absurd (ha1.trans rfl) hne
            subst hb; exact adj_zero_groupAnnihilatorGraph ha⟩
      let τ := Equiv.swap (0 : ZMod (2 ^ 1)) 1
      have hswap : ∃ σ : groupAnnihilatorGraph (ZMod (2 ^ 1)) ≃g
          groupAnnihilatorGraph (ZMod (2 ^ 1)),
          σ (0 : ZMod (2 ^ 1)) = (1 : ZMod (2 ^ 1)) :=
        ⟨⟨τ, fun {a b} ↦ by
          change (groupAnnihilatorGraph (ZMod (2 ^ 1))).Adj (τ a) (τ b) ↔
            (groupAnnihilatorGraph (ZMod (2 ^ 1))).Adj a b
          rw [hadj2, hadj2, τ.injective.ne_iff]⟩, by simp [τ]⟩
      exact (by simp : (1 : ZMod (2 ^ 1)) ∉ cyclicOrbit 2 1 1)
        ((hall 1 le_rfl 0 (by simp)) ▸ hswap)
    · have h2_mem : (2 : ZMod (2 ^ 2)) ∈ cyclicOrbit 2 2 0 :=
        (hall 0 (by omega) 1 (mem_cyclicOrbit_iff.mpr ⟨1, by simp⟩)) ▸
          exists_aut_groupAnnihilatorGraph_four_one_eq_two
      exact Set.disjoint_left.mp (disjoint_cyclicOrbit hp (by omega) (by omega) (by omega))
        h2_mem (mem_cyclicOrbit_iff.mpr ⟨1, by simp⟩)
  · intro hnot i hi x hx
    exact autOrbit_groupAnnihilatorGraph_eq_cyclicOrbit hp (by have := hp.two_le; omega) hi hx

/-- At the zero orbit `i = n` (`n ≥ 1`), `cyclicOrbit p n n` has cardinality `1` whereas
`Nat.totient (p ^ n) / p ^ n = 0`. -/
theorem ncard_cyclicOrbit_self_and_totient_div {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) :
    (cyclicOrbit p n n).ncard = 1 ∧ Nat.totient (p ^ n) / p ^ n = 0 := by
  refine ⟨by rw [cyclicOrbit_self, Set.ncard_singleton], Nat.div_eq_of_lt ?_⟩
  rw [Nat.totient_prime_pow hp hn]
  exact (Nat.mul_lt_mul_of_pos_left (Nat.sub_lt hp.pos Nat.zero_lt_one)
    (Nat.pow_pos hp.pos)).trans_eq (by rw [← pow_succ, Nat.sub_add_cancel hn])

end OrbitBridge

/-! ### 2. Group Homomorphisms vs. Graph Homomorphisms & Zero-Preserving Degenerations -/

/-- Any additive group homomorphism preserving adjacency of group-annihilator graphs is injective,
since every nonzero kernel element is adjacent to `0`. -/
theorem injective_of_groupAnnihilatorGraph_hom {G₁ G₂ : Type*} [AddCommGroup G₁] [AddCommGroup G₂]
    (τ : G₁ →+ G₂)
    (hτ : ∀ a b : G₁, (groupAnnihilatorGraph G₁).Adj a b →
      (groupAnnihilatorGraph G₂).Adj (τ a) (τ b)) :
    Function.Injective τ := by
  rw [injective_iff_map_eq_zero]; intro a ha; by_contra ha0
  have hadj := hτ 0 a (zero_adj_groupAnnihilatorGraph ha0)
  rw [map_zero, ha] at hadj; exact (groupAnnihilatorGraph G₂).loopless.irrefl 0 hadj

section GroupVsGraphHom

/-- For prime `p`, `τ : ZMod (p ^ k) →+ ZMod (p ^ l)` is injective iff `k ≤ l` and
`τ 1 ∈ cyclicOrbit p l (l - k)`. -/
theorem injective_addMonoidHom_zmod_prime_pow_iff {p k l : ℕ} (hp : p.Prime)
    (τ : ZMod (p ^ k) →+ ZMod (p ^ l)) :
    Function.Injective τ ↔ k ≤ l ∧ τ 1 ∈ cyclicOrbit p l (l - k) := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  have : NeZero (p ^ l) := ⟨pow_ne_zero l hp.ne_zero⟩
  set t := cyclicOrbitExp p l (τ 1); have ht_le := cyclicOrbitExp_le hp (τ 1)
  obtain ⟨u, hu⟩ := mem_cyclicOrbit_iff.mp (mem_cyclicOrbit_cyclicOrbitExp hp (τ 1))
  have hτ_nat : ∀ m : ℕ, τ (m : ZMod (p ^ k)) =
      ((m * p ^ t : ℕ) : ZMod (p ^ l)) * (u : ZMod (p ^ l)) := fun m ↦ by
    have hsmul : τ (m • (1 : ZMod (p ^ k))) = m • τ 1 := map_nsmul τ m 1
    rw [nsmul_eq_mul, mul_one, nsmul_eq_mul, hu, ← mul_assoc] at hsmul
    rw [Nat.cast_mul, Nat.cast_pow]; exact hsmul
  have hkill : l ≤ k + t := by
    have h0 := hτ_nat (p ^ k); rw [ZMod.natCast_self, map_zero] at h0
    have hp0 : ((p ^ (k + t) : ℕ) : ZMod (p ^ l)) = 0 := by
      rw [pow_add]; exact u.isUnit.mul_left_eq_zero.mp h0.symm
    exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp ((ZMod.natCast_eq_zero_iff _ _).mp hp0)
  constructor
  · intro hinj
    have hkl : k ≤ l := (Nat.pow_le_pow_iff_right hp.one_lt).mp
      (by simpa only [ZMod.card] using Fintype.card_le_of_injective τ hinj)
    refine ⟨hkl, (mem_cyclicOrbit_iff_cyclicOrbitExp_eq hp (Nat.sub_le l k)).mpr ?_⟩
    have htl : t ≤ l - k := by
      by_contra! hgt
      have hne0 : ((p ^ (l - t) : ℕ) : ZMod (p ^ k)) ≠ 0 := fun h0 ↦ by
        have := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp ((ZMod.natCast_eq_zero_iff _ _).mp h0)
        omega
      have hmap0 : τ ((p ^ (l - t) : ℕ) : ZMod (p ^ k)) = 0 := by
        rw [hτ_nat (p ^ (l - t)), ← pow_add, Nat.sub_add_cancel ht_le, ZMod.natCast_self, zero_mul]
      exact hne0 (hinj (hmap0.trans (map_zero τ).symm))
    omega
  · rintro ⟨hkl, hmem⟩
    have ht_eq := (mem_cyclicOrbit_iff_cyclicOrbitExp_eq hp (Nat.sub_le l k)).mp hmem
    rw [injective_iff_map_eq_zero]; intro a ha
    have h0 := hτ_nat a.val; rw [ZMod.natCast_zmod_val, ha] at h0
    have hdvd : p ^ l ∣ a.val * p ^ (l - k) := by
      rw [← ZMod.natCast_eq_zero_iff, ← ht_eq]; exact u.isUnit.mul_left_eq_zero.mp h0.symm
    rw [show p ^ l = p ^ k * p ^ (l - k) by rw [← pow_add, Nat.add_sub_of_le hkl]] at hdvd
    rw [← ZMod.natCast_zmod_val a, ZMod.natCast_eq_zero_iff]
    exact (Nat.mul_dvd_mul_iff_right (Nat.pow_pos hp.pos)).mp hdvd

/-- An injective additive homomorphism `τ : ZMod (p ^ k) →+ ZMod (p ^ l)` shifts cyclic orbits by
`l - k`: `τ '' cyclicOrbit p k i ⊆ cyclicOrbit p l (i + (l - k))`. -/
theorem image_cyclicOrbit_subset_of_injective_addMonoidHom {p k l i : ℕ} (hp : p.Prime)
    {τ : ZMod (p ^ k) →+ ZMod (p ^ l)} (hinj : Function.Injective τ) :
    τ '' cyclicOrbit p k i ⊆ cyclicOrbit p l (i + (l - k)) := by
  obtain ⟨_, h1mem⟩ := (injective_addMonoidHom_zmod_prime_pow_iff hp τ).mp hinj
  obtain ⟨v, hv⟩ := mem_cyclicOrbit_iff.mp h1mem
  rintro _ ⟨x, hx, rfl⟩
  rw [cyclicOrbit_eq_coprime_int_set] at hx; obtain ⟨α, hα, rfl⟩ := hx
  have hcast : τ ((p ^ i : ZMod (p ^ k)) * (α : ZMod (p ^ k))) = (((p ^ i : ℕ) : ℤ) * α) • τ 1 := by
    rw [← map_zsmul, zsmul_eq_mul, mul_one, Int.cast_mul, Int.cast_natCast, Nat.cast_pow]
  rw [hcast, hv, zsmul_eq_mul, Int.cast_mul, Int.cast_natCast, Nat.cast_pow]
  have hαl : IsCoprime α ((p ^ l : ℕ) : ℤ) := by simpa only [Nat.cast_pow] using hα.pow_right
  rw [mem_cyclicOrbit_iff]
  refine ⟨ZMod.unitOfIsCoprime α hαl * v, ?_⟩
  simp only [Units.val_mul, pow_add]
  change (p : ZMod (p ^ l)) ^ i * (α : ZMod (p ^ l)) *
      ((p : ZMod (p ^ l)) ^ (l - k) * (v : ZMod (p ^ l))) =
    (p : ZMod (p ^ l)) ^ i * (p : ZMod (p ^ l)) ^ (l - k) *
      ((α : ZMod (p ^ l)) * (v : ZMod (p ^ l)))
  ring

/-- An additive homomorphism `ZMod (p ^ k) →+ ZMod (p ^ l)` preserves adjacency of
group-annihilator graphs if and only if it is injective. -/
theorem groupAnnihilatorGraph_hom_of_addMonoidHom_iff {p k l : ℕ} (hp : p.Prime)
    (τ : ZMod (p ^ k) →+ ZMod (p ^ l)) :
    (∀ a b : ZMod (p ^ k),
      (groupAnnihilatorGraph (ZMod (p ^ k))).Adj a b →
      (groupAnnihilatorGraph (ZMod (p ^ l))).Adj (τ a) (τ b)) ↔
      Function.Injective τ := by
  refine ⟨injective_of_groupAnnihilatorGraph_hom τ, fun hinj a b hab ↦ ?_⟩
  obtain ⟨hkl, -⟩ := (injective_addMonoidHom_zmod_prime_pow_iff hp τ).mp hinj
  obtain ⟨hne, hsum⟩ := (groupAnnihilatorGraph_adj_iff_cyclicOrbitExp hp).mp hab
  refine (groupAnnihilatorGraph_adj_iff_cyclicOrbitExp hp).mpr ⟨hinj.ne hne, ?_⟩
  have hexp_ge : ∀ x : ZMod (p ^ k),
      cyclicOrbitExp p k x + (l - k) ≤ cyclicOrbitExp p l (τ x) := fun x ↦ by
    by_cases hx : x = 0
    · subst hx; rw [map_zero, cyclicOrbitExp_zero, cyclicOrbitExp_zero]; omega
    · have := (cyclicOrbitExp_lt_iff_ne_zero hp).mpr hx
      have himg := image_cyclicOrbit_subset_of_injective_addMonoidHom hp hinj
        ⟨x, mem_cyclicOrbit_cyclicOrbitExp hp x, rfl⟩
      rw [(mem_cyclicOrbit_iff_cyclicOrbitExp_eq hp (by omega)).mp himg]
  have := hexp_ge a; have := hexp_ge b; omega

/-- Bundled graph homomorphism induced by an injective additive group homomorphism
`τ : ZMod (p ^ k) →+ ZMod (p ^ l)`. -/
def toGroupAnnihilatorGraphHom {p k l : ℕ} (hp : p.Prime)
    (τ : ZMod (p ^ k) →+ ZMod (p ^ l)) (hinj : Function.Injective τ) :
    groupAnnihilatorGraph (ZMod (p ^ k)) →g
      groupAnnihilatorGraph (ZMod (p ^ l)) where
  toFun := τ
  map_rel' := (groupAnnihilatorGraph_hom_of_addMonoidHom_iff hp τ).mpr hinj _ _

@[simp]
theorem toGroupAnnihilatorGraphHom_apply {p k l : ℕ} (hp : p.Prime)
    (τ : ZMod (p ^ k) →+ ZMod (p ^ l)) (hinj : Function.Injective τ) (x : ZMod (p ^ k)) :
    toGroupAnnihilatorGraphHom hp τ hinj x = τ x := (rfl)

/-- Counterexample on `ℤ/3^2ℤ`: multiplication by `3` maps every `cyclicOrbit 3 2 i` into
`cyclicOrbit 3 2 (min (i + 1) 2)`, yet fails to preserve `(0, 3)`. -/
theorem exists_orbit_mapping_addMonoidHom_not_graphHom :
    ∃ τ : ZMod (3 ^ 2) →+ ZMod (3 ^ 2),
      (∀ i ≤ 2, τ '' cyclicOrbit 3 2 i ⊆ cyclicOrbit 3 2 (min (i + 1) 2)) ∧
      (groupAnnihilatorGraph (ZMod (3 ^ 2))).Adj 0 3 ∧
      ¬ (groupAnnihilatorGraph (ZMod (3 ^ 2))).Adj (τ 0) (τ 3) := by
  let τ : ZMod (3 ^ 2) →+ ZMod (3 ^ 2) := (3 : ℕ) • AddMonoidHom.id (ZMod (3 ^ 2))
  refine ⟨τ, ?_, zero_adj_groupAnnihilatorGraph (by decide), fun hadj ↦ ?_⟩
  · rintro i hi _ ⟨x, hx, rfl⟩
    obtain ⟨u, rfl⟩ := mem_cyclicOrbit_iff.mp hx
    change (3 : ℕ) • ((3 ^ i : ZMod (3 ^ 2)) * (u : ZMod (3 ^ 2))) ∈ cyclicOrbit 3 2 (min (i + 1) 2)
    rw [nsmul_eq_mul, ← mul_assoc, Nat.cast_ofNat, ← pow_succ']
    by_cases hi2 : i + 1 ≤ 2
    · rw [Nat.min_eq_left hi2]; exact mem_cyclicOrbit_iff.mpr ⟨u, rfl⟩
    · have hi_eq : i = 2 := by omega
      subst hi_eq
      rw [show min (2 + 1) 2 = 2 by omega, cyclicOrbit_self, Set.mem_singleton_iff,
        show (3 : ZMod (3 ^ 2)) ^ (2 + 1) = 0 by decide, zero_mul]
  · rw [map_zero, show τ 3 = 0 by decide] at hadj
    exact (groupAnnihilatorGraph (ZMod (3 ^ 2))).loopless.irrefl 0 hadj

private def primePowShiftHom {p k l : ℕ} (hkl : k ≤ l) : ZMod (p ^ k) →+ ZMod (p ^ l) :=
  ZMod.lift (p ^ k) ⟨zmultiplesHom (ZMod (p ^ l)) (p ^ (l - k) : ZMod (p ^ l)), by
    change ((p ^ k : ℕ) : ℤ) • (p ^ (l - k) : ZMod (p ^ l)) = 0
    rw [natCast_zsmul, nsmul_eq_mul, Nat.cast_pow, ← pow_add, Nat.add_sub_of_le hkl,
      ← Nat.cast_pow, ZMod.natCast_self]⟩

private theorem primePowShiftHom_one {p k l : ℕ} (hkl : k ≤ l) :
    primePowShiftHom (p := p) hkl 1 = (p ^ (l - k) : ZMod (p ^ l)) := by
  rw [show (1 : ZMod (p ^ k)) = ((1 : ℤ) : ZMod (p ^ k)) by simp, primePowShiftHom, ZMod.lift_coe]
  simp

/-- For prime `p`, `k < l`, and `2 < p ^ k`, there exists a zero-preserving graph homomorphism
`Γ(ℤ/p^kℤ) →g Γ(ℤ/p^lℤ)` whose underlying map is not an additive group homomorphism. -/
theorem exists_groupAnnihilatorGraph_hom_not_addMonoidHom {p k l : ℕ} (hp : p.Prime)
    (hkl : k < l) (hcard : 2 < p ^ k) :
    ∃ φ : groupAnnihilatorGraph (ZMod (p ^ k)) →g
        groupAnnihilatorGraph (ZMod (p ^ l)),
      φ 0 = 0 ∧ ∀ τ : ZMod (p ^ k) →+ ZMod (p ^ l),
        (φ : ZMod (p ^ k) → ZMod (p ^ l)) ≠ τ := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  have : NeZero (p ^ l) := ⟨pow_ne_zero l hp.ne_zero⟩
  have : Nontrivial (ZMod (p ^ k)) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rw [ZMod.card]; omega)
  have : Nontrivial (ZMod (p ^ l)) := Fintype.one_lt_card_iff_nontrivial.mp
    (by rw [ZMod.card]; exact lt_trans (by omega) (Nat.pow_lt_pow_right hp.one_lt hkl))
  let ψ := primePowShiftHom (p := p) hkl.le
  have hψ_one : ψ 1 = (p ^ (l - k) : ZMod (p ^ l)) := primePowShiftHom_one hkl.le
  have hψ_hom := (groupAnnihilatorGraph_hom_of_addMonoidHom_iff hp ψ).mpr
    ((injective_addMonoidHom_zmod_prime_pow_iff hp ψ).mpr
      ⟨hkl.le, mem_cyclicOrbit_iff.mpr ⟨1, by simpa using hψ_one⟩⟩)
  have h1_adj : ∀ b : ZMod (p ^ k),
      (groupAnnihilatorGraph (ZMod (p ^ k))).Adj 1 b → b = 0 := fun b hb ↦ by
    have : cyclicOrbitExp p k 1 = 0 :=
      (mem_cyclicOrbit_iff_cyclicOrbitExp_eq hp (Nat.zero_le k)).mp
        (mem_cyclicOrbit_iff.mpr ⟨1, by simp⟩)
    have := ((groupAnnihilatorGraph_adj_iff_cyclicOrbitExp hp).mp hb).2
    by_contra hb0; have := (cyclicOrbitExp_lt_iff_ne_zero hp).mpr hb0; omega
  let f : ZMod (p ^ k) → ZMod (p ^ l) := fun x ↦ if x = 1 then 1 else ψ x
  have hf_hom : ∀ {a b : ZMod (p ^ k)},
      (groupAnnihilatorGraph (ZMod (p ^ k))).Adj a b →
      (groupAnnihilatorGraph (ZMod (p ^ l))).Adj (f a) (f b) := fun {a b} hab ↦ by
    by_cases ha : a = 1
    · subst ha; rw [h1_adj b hab]; simp only [f, ↓reduceIte, zero_ne_one, map_zero]
      exact adj_zero_groupAnnihilatorGraph one_ne_zero
    · by_cases hb : b = 1
      · subst hb; rw [h1_adj a hab.symm]; simp only [f, ↓reduceIte, zero_ne_one, map_zero]
        exact zero_adj_groupAnnihilatorGraph one_ne_zero
      · simp only [f, ha, hb, ↓reduceIte]; exact hψ_hom a b hab
  refine ⟨⟨f, hf_hom⟩, by simp [f, zero_ne_one], fun τ hτ ↦ ?_⟩
  have hneg1_ne1 : (-1 : ZMod (p ^ k)) ≠ 1 := fun heq ↦ by
    have h2 : ((2 : ℕ) : ZMod (p ^ k)) = 0 := by
      calc ((2 : ℕ) : ZMod (p ^ k)) = 1 + 1 := by norm_num
        _ = 1 + (-1) := by rw [heq]
        _ = 0 := add_neg_cancel 1
    have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 (p ^ k)).mp h2); omega
  have hτ1 : τ 1 = 1 := by
    have h := congrFun hτ 1; change f 1 = τ 1 at h; simpa [f] using h.symm
  have hτneg1 : τ (-1) = -(p ^ (l - k) : ZMod (p ^ l)) := by
    have h := congrFun hτ (-1); change f (-1) = τ (-1) at h
    rw [← h]; simp [f, hneg1_ne1, map_neg, hψ_one]
  have h1_eq : (1 : ZMod (p ^ l)) = (p ^ (l - k) : ZMod (p ^ l)) := sub_eq_zero.mp <| by
    rw [sub_eq_add_neg, ← hτ1, ← hτneg1, ← map_add, add_neg_cancel, map_zero]
  have h1_orb0 : (1 : ZMod (p ^ l)) ∈ cyclicOrbit p l 0 := mem_cyclicOrbit_iff.mpr ⟨1, by simp⟩
  have h1_orbl : (1 : ZMod (p ^ l)) ∈ cyclicOrbit p l (l - k) :=
    mem_cyclicOrbit_iff.mpr ⟨1, by simpa using h1_eq⟩
  exact Set.disjoint_left.mp
    (disjoint_cyclicOrbit hp (Nat.zero_le l) (Nat.sub_le l k) (by omega)) h1_orb0 h1_orbl

end GroupVsGraphHom

section ZeroPreservingEdgeDegeneration

/-- An edge `(a, b)` of `Γ(ℤ/p^kℤ)` degenerates to `(a', b')` of `Γ(ℤ/p^lℤ)` via a graph
homomorphism whose sole preimage of `0` is `0`. -/
def ZeroPreservingEdgeDegeneratesTo (p k l : ℕ) (a b : ZMod (p ^ k)) (a' b' : ZMod (p ^ l)) :
    Prop :=
  (groupAnnihilatorGraph (ZMod (p ^ k))).Adj a b ∧
  (groupAnnihilatorGraph (ZMod (p ^ l))).Adj a' b' ∧
  ∃ φ : groupAnnihilatorGraph (ZMod (p ^ k)) →g
      groupAnnihilatorGraph (ZMod (p ^ l)),
    (∀ x : ZMod (p ^ k), φ x = 0 ↔ x = 0) ∧ φ a = a' ∧ φ b = b'

/-- Definitional equality for `ZeroPreservingEdgeDegeneratesTo`. -/
theorem zeroPreservingEdgeDegeneratesTo_def (p k l : ℕ) (a b : ZMod (p ^ k))
    (a' b' : ZMod (p ^ l)) :
    ZeroPreservingEdgeDegeneratesTo p k l a b a' b' =
      ((groupAnnihilatorGraph (ZMod (p ^ k))).Adj a b ∧
      (groupAnnihilatorGraph (ZMod (p ^ l))).Adj a' b' ∧
      ∃ φ : groupAnnihilatorGraph (ZMod (p ^ k)) →g
          groupAnnihilatorGraph (ZMod (p ^ l)),
        (∀ x : ZMod (p ^ k), φ x = 0 ↔ x = 0) ∧ φ a = a' ∧ φ b = b') := (rfl)

@[simp, grind =]
theorem zeroPreservingEdgeDegeneratesTo_iff {p k l : ℕ} {a b : ZMod (p ^ k)}
    {a' b' : ZMod (p ^ l)} :
    ZeroPreservingEdgeDegeneratesTo p k l a b a' b' ↔
      (groupAnnihilatorGraph (ZMod (p ^ k))).Adj a b ∧
      (groupAnnihilatorGraph (ZMod (p ^ l))).Adj a' b' ∧
      ∃ φ : groupAnnihilatorGraph (ZMod (p ^ k)) →g
          groupAnnihilatorGraph (ZMod (p ^ l)),
        (∀ x : ZMod (p ^ k), φ x = 0 ↔ x = 0) ∧ φ a = a' ∧ φ b = b' := Iff.rfl

private theorem card_nonzero_orbitExp_ge {p n m : ℕ} [NeZero p] (hp : p.Prime) (hm : m ≤ n) :
    (Finset.univ.filter fun y : ZMod (p ^ n) ↦ y ≠ 0 ∧ n - m ≤ cyclicOrbitExp p n y).card =
      p ^ m - 1 := by
  have h0_mem : (0 : ZMod (p ^ n)) ∈
      Finset.univ.filter fun y : ZMod (p ^ n) ↦ n - m ≤ cyclicOrbitExp p n y := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, cyclicOrbitExp_zero]; omega
  rw [show (Finset.univ.filter fun y : ZMod (p ^ n) ↦ y ≠ 0 ∧ n - m ≤ cyclicOrbitExp p n y) =
      (Finset.univ.filter fun y : ZMod (p ^ n) ↦ n - m ≤ cyclicOrbitExp p n y).erase 0 by
    ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase],
    Finset.card_erase_of_mem h0_mem, card_filter_cyclicOrbitExp_ge hp hm]

private theorem card_nonzero_cliquePart {p n : ℕ} [NeZero p] (hp : p.Prime) :
    (Finset.univ.filter fun z : ZMod (p ^ n) ↦ z ≠ 0 ∧ n ≤ 2 * cyclicOrbitExp p n z).card =
      p ^ (n / 2) - 1 := by
  rw [show (Finset.univ.filter fun z : ZMod (p ^ n) ↦ z ≠ 0 ∧ n ≤ 2 * cyclicOrbitExp p n z) =
      (Finset.univ.filter fun z : ZMod (p ^ n) ↦ z ≠ 0 ∧ n - (n / 2) ≤ cyclicOrbitExp p n z) by
    ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact and_congr_right fun _ ↦ by omega,
    card_nonzero_orbitExp_ge hp (Nat.div_le_self n 2)]

/-- Extend an injection `g₀ : U → T` (`U ⊆ S`, `T ⊆ C`) to an injection `g : S → C` whenever
`S.card ≤ C.card` and `C` is nonempty (via `dflt`). -/
private theorem exists_injOn_extend {α β : Type*} {U S : Finset α} {C : Finset β}
    (hUS : U ⊆ S) (hcard : S.card ≤ C.card) {g₀ : α → β}
    (hg₀_inj : Set.InjOn g₀ U) (hg₀_mem : ∀ x ∈ U, g₀ x ∈ C) (dflt : β) :
    ∃ g : α → β, Set.InjOn g S ∧ (∀ x ∈ S, g x ∈ C) ∧ (∀ x ∈ U, g x = g₀ x) := by
  classical
  let img := U.image g₀; let SR := S \ U; let CR := C \ img
  have himg_sub : img ⊆ C := fun y hy ↦ by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy; exact hg₀_mem x hx
  have hrem : SR.card ≤ CR.card := by
    rw [Finset.card_sdiff_of_subset hUS, Finset.card_sdiff_of_subset himg_sub,
      Finset.card_image_of_injOn hg₀_inj]; omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (by simpa only [Fintype.card_coe] using hrem : Fintype.card SR ≤ Fintype.card CR)
  let g : α → β := fun x ↦ if hx : x ∈ U then g₀ x else if hR : x ∈ SR then (e ⟨x, hR⟩).1 else dflt
  refine ⟨g, fun x hx y hy hxy ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ by simp [g, hx]⟩
  · by_cases hxU : x ∈ U <;> by_cases hyU : y ∈ U
    · simp only [g, hxU, hyU, ↓reduceDIte] at hxy; exact hg₀_inj hxU hyU hxy
    · have hyR : y ∈ SR := Finset.mem_sdiff.mpr ⟨hy, hyU⟩
      simp only [g, hxU, hyU, hyR, ↓reduceDIte] at hxy
      exact absurd (hxy ▸ Finset.mem_image_of_mem g₀ hxU) (Finset.mem_sdiff.mp (e ⟨y, hyR⟩).2).2
    · have hxR : x ∈ SR := Finset.mem_sdiff.mpr ⟨hx, hxU⟩
      simp only [g, hxU, hyU, hxR, ↓reduceDIte] at hxy
      exact absurd (hxy.symm ▸ Finset.mem_image_of_mem g₀ hyU)
        (Finset.mem_sdiff.mp (e ⟨x, hxR⟩).2).2
    · have hxR : x ∈ SR := Finset.mem_sdiff.mpr ⟨hx, hxU⟩
      have hyR : y ∈ SR := Finset.mem_sdiff.mpr ⟨hy, hyU⟩
      simp only [g, hxU, hyU, hxR, hyR, ↓reduceDIte] at hxy
      exact congrArg Subtype.val (e.injective (Subtype.ext hxy))
  · by_cases hxU : x ∈ U
    · simp only [g, hxU, ↓reduceDIte]; exact hg₀_mem x hxU
    · have hxR : x ∈ SR := Finset.mem_sdiff.mpr ⟨hx, hxU⟩
      simp only [g, hxU, hxR, ↓reduceDIte]; exact (Finset.mem_sdiff.mp (e ⟨x, hxR⟩).2).1

private theorem exists_nonzero_coloring {p k : ℕ} [NeZero p] (hp : p.Prime) (hk : 2 ≤ k) :
    ∃ (S : Finset (Option (ZMod (p ^ k)))) (c : ZMod (p ^ k) → Option (ZMod (p ^ k))),
      S.card = (if Even k then p ^ (k / 2) - 1 else p ^ (k / 2)) ∧
      (∀ x, c x ∈ S) ∧
      (∀ x : ZMod (p ^ k), x ≠ 0 → k ≤ 2 * cyclicOrbitExp p k x → c x = some x) ∧
      (∀ x y : ZMod (p ^ k), x ≠ 0 → y ≠ 0 →
        (groupAnnihilatorGraph (ZMod (p ^ k))).Adj x y → c x ≠ c y) := by
  let Y₁ : Finset (ZMod (p ^ k)) :=
    Finset.univ.filter fun x : ZMod (p ^ k) ↦ x ≠ 0 ∧ k ≤ 2 * cyclicOrbitExp p k x
  have hY₁_card : Y₁.card = p ^ (k / 2) - 1 := card_nonzero_cliquePart hp
  have hnotY₁ : ∀ x : ZMod (p ^ k), x ≠ 0 → x ∉ Y₁ → 2 * cyclicOrbitExp p k x < k :=
    fun x hx0 hxY ↦ by
      by_contra! hge; exact hxY (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx0, hge⟩)
  by_cases hek : Even k
  · let y₀ : ZMod (p ^ k) := (p ^ (k / 2) : ZMod (p ^ k))
    have hy₀_exp : cyclicOrbitExp p k y₀ = k / 2 :=
      (mem_cyclicOrbit_iff_cyclicOrbitExp_eq hp (by omega)).mp
        (mem_cyclicOrbit_iff.mpr ⟨1, by simp [y₀]⟩)
    have hy₀_Y₁ : y₀ ∈ Y₁ := Finset.mem_filter.mpr
      ⟨Finset.mem_univ y₀, (cyclicOrbitExp_lt_iff_ne_zero hp).mp (by omega), by
        obtain ⟨t, rfl⟩ := hek; omega⟩
    let c : ZMod (p ^ k) → Option (ZMod (p ^ k)) := fun x ↦ some (if x ∈ Y₁ then x else y₀)
    refine ⟨Y₁.image some, c,
      by rw [Finset.card_image_of_injective _ (Option.some_injective _), hY₁_card, ite_eq_left hek],
      fun x ↦ by dsimp only [c]; split_ifs with hx <;> exact Finset.mem_image_of_mem some ‹_›,
      fun x hx0 hxe ↦ by
        have hxY : x ∈ Y₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx0, hxe⟩
        simp only [c, hxY, ↓reduceIte],
      fun x y hx0 hy0 hxy heq ↦ ?_⟩
    have hsum := ((groupAnnihilatorGraph_adj_iff_cyclicOrbitExp hp).mp hxy).2
    have hval := Option.some.inj heq; obtain ⟨t, rfl⟩ := hek
    by_cases hxY : x ∈ Y₁ <;> by_cases hyY : y ∈ Y₁
    · simp only [hxY, hyY, ↓reduceIte] at hval; exact hxy.ne hval
    · simp only [hxY, hyY, ↓reduceIte] at hval; subst hval; have := hnotY₁ y hy0 hyY; omega
    · simp only [hxY, hyY, ↓reduceIte] at hval; subst hval; have := hnotY₁ x hx0 hxY; omega
    · have := hnotY₁ x hx0 hxY; have := hnotY₁ y hy0 hyY; omega
  · let S : Finset (Option (ZMod (p ^ k))) := insert none (Y₁.image some)
    let c : ZMod (p ^ k) → Option (ZMod (p ^ k)) := fun x ↦ if x ∈ Y₁ then some x else none
    refine ⟨S, c,
      by rw [Finset.card_insert_of_notMem (by simp),
          Finset.card_image_of_injective _ (Option.some_injective _), hY₁_card,
          Nat.sub_add_cancel (Nat.one_le_pow _ _ hp.pos), ite_eq_right hek],
      fun x ↦ by dsimp only [c, S]; split_ifs with hx
                 · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem some hx)
                 · exact Finset.mem_insert_self _ _,
      fun x hx0 hxe ↦ by
        have hxY : x ∈ Y₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx0, hxe⟩
        simp only [c, hxY, ↓reduceIte],
      fun x y hx0 hy0 hxy ↦ ?_⟩
    have hsum := ((groupAnnihilatorGraph_adj_iff_cyclicOrbitExp hp).mp hxy).2
    by_cases hxY : x ∈ Y₁ <;> by_cases hyY : y ∈ Y₁
    · simp only [c, hxY, hyY, ↓reduceIte, ne_eq, Option.some.injEq]; exact hxy.ne
    · simp [c, hxY, hyY]
    · simp [c, hxY, hyY]
    · have := hnotY₁ x hx0 hxY; have := hnotY₁ y hy0 hyY; omega

private theorem exists_max_nonzero_clique {p l : ℕ} [NeZero p] (hp : p.Prime) (hl : 2 ≤ l)
    (a' : ZMod (p ^ l)) :
    ∃ C : Finset (ZMod (p ^ l)),
      (∀ z ∈ C, z ≠ 0) ∧
      (groupAnnihilatorGraph (ZMod (p ^ l))).IsClique (C : Set (ZMod (p ^ l))) ∧
      (∀ z : ZMod (p ^ l), z ≠ 0 → l ≤ 2 * cyclicOrbitExp p l z → z ∈ C) ∧
      C.card = if Even l then p ^ (l / 2) - 1 else p ^ (l / 2) := by
  classical
  let Y : Finset (ZMod (p ^ l)) :=
    Finset.univ.filter fun z : ZMod (p ^ l) ↦ z ≠ 0 ∧ l ≤ 2 * cyclicOrbitExp p l z
  have hY_card : Y.card = p ^ (l / 2) - 1 := card_nonzero_cliquePart hp
  by_cases heven : Even l
  · refine ⟨Y, fun z hz ↦ (Finset.mem_filter.mp hz).2.1, fun x hx y hy hne ↦
        isClique_cyclicOrbitExp_ge hp
          (Finset.mem_filter.mp hx).2.2 (Finset.mem_filter.mp hy).2.2 hne,
      fun z hz hle ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz, hle⟩, by simp [heven, hY_card]⟩
  · have ⟨m, hm⟩ := Nat.not_even_iff_odd.mp heven
    let orbMid : Finset (ZMod (p ^ l)) :=
      Finset.univ.filter fun z : ZMod (p ^ l) ↦ z ∈ cyclicOrbit p l m
    have hcard_orb : 1 < orbMid.card := by
      have heq : orbMid.card = Nat.card (cyclicOrbit p l m) := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      rw [heq, card_cyclicOrbit hp (by omega), Nat.totient_prime_pow hp (by omega),
        show l - 1 = m + m by omega, pow_add, mul_assoc,
        Nat.mul_div_cancel_left _ (Nat.pow_pos hp.pos)]
      have h1 : 2 ≤ p ^ m :=
        hp.two_le.trans ((pow_one p).symm.le.trans (Nat.pow_le_pow_right hp.pos (by omega)))
      have h2 : 1 ≤ p - 1 := by have := hp.two_le; omega
      have := (by omega : 2 ≤ p ^ m * 1).trans (Nat.mul_le_mul_left _ h2); omega
    obtain ⟨w₀, hw₀_orb, _⟩ : ∃ w₀ : ZMod (p ^ l), w₀ ∈ cyclicOrbit p l m ∧ w₀ ≠ a' := by
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hcard_orb
      by_cases hxa : x = a'
      · exact ⟨y, (Finset.mem_filter.mp hy).2, fun hya ↦ hxy (hxa.trans hya.symm)⟩
      · exact ⟨x, (Finset.mem_filter.mp hx).2, hxa⟩
    have hw₀_exp : cyclicOrbitExp p l w₀ = m :=
      (mem_cyclicOrbit_iff_cyclicOrbitExp_eq hp (by omega)).mp hw₀_orb
    have hw₀_ne0 : w₀ ≠ 0 := (cyclicOrbitExp_lt_iff_ne_zero hp).mp (by omega)
    have hw₀_notY : w₀ ∉ Y := fun hmem ↦ by have := (Finset.mem_filter.mp hmem).2.2; omega
    refine ⟨insert w₀ Y,
      fun z hz ↦ (Finset.mem_insert.mp hz).elim (· ▸ hw₀_ne0)
        (fun h ↦ (Finset.mem_filter.mp h).2.1),
      fun x hx y hy hne ↦ ?_,
      fun z hz hle ↦ Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz, hle⟩),
      by rw [ite_eq_right heven, Finset.card_insert_of_notMem hw₀_notY, hY_card,
        Nat.sub_add_cancel (Nat.one_le_pow _ _ hp.pos)]⟩
    rcases Finset.mem_insert.mp hx with rfl | hxY <;> rcases Finset.mem_insert.mp hy with rfl | hyY
    · exact absurd rfl hne
    · have := (Finset.mem_filter.mp hyY).2.2
      exact (groupAnnihilatorGraph_adj_iff_cyclicOrbitExp hp).mpr ⟨hne, by omega⟩
    · have := (Finset.mem_filter.mp hxY).2.2
      exact (groupAnnihilatorGraph_adj_iff_cyclicOrbitExp hp).mpr ⟨hne, by omega⟩
    · exact isClique_cyclicOrbitExp_ge hp
        (Finset.mem_filter.mp hxY).2.2 (Finset.mem_filter.mp hyY).2.2 hne

private theorem zeroPreserving_of_clique_coloring {p k l : ℕ} {α : Type*}
    {S : Finset α} {C₂ : Finset (ZMod (p ^ l))} {a b : ZMod (p ^ k)} {a' b' : ZMod (p ^ l)}
    (hab : (groupAnnihilatorGraph (ZMod (p ^ k))).Adj a b)
    (hab' : (groupAnnihilatorGraph (ZMod (p ^ l))).Adj a' b')
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hC₂_ne0 : ∀ z ∈ C₂, z ≠ 0)
    (hC₂_clq :
      (groupAnnihilatorGraph (ZMod (p ^ l))).IsClique (C₂ : Set (ZMod (p ^ l))))
    {c : ZMod (p ^ k) → α} {g : α → ZMod (p ^ l)} (hc_S : ∀ x, c x ∈ S)
    (hc_adj : ∀ x y : ZMod (p ^ k), x ≠ 0 → y ≠ 0 →
      (groupAnnihilatorGraph (ZMod (p ^ k))).Adj x y → c x ≠ c y)
    (hginj : Set.InjOn g S) (hgmem : ∀ s ∈ S, g s ∈ C₂) (hga : g (c a) = a') (hgb : g (c b) = b') :
    ZeroPreservingEdgeDegeneratesTo p k l a b a' b' := by
  let φfun : ZMod (p ^ k) → ZMod (p ^ l) := fun x ↦ if x = 0 then 0 else g (c x)
  have hφ_hom : ∀ {x y : ZMod (p ^ k)},
      (groupAnnihilatorGraph (ZMod (p ^ k))).Adj x y →
      (groupAnnihilatorGraph (ZMod (p ^ l))).Adj (φfun x) (φfun y) := by
    intro x y hxy
    by_cases hx0 : x = 0
    · subst hx0; simp only [φfun, ↓reduceIte, hxy.ne.symm]
      exact zero_adj_groupAnnihilatorGraph (hC₂_ne0 _ (hgmem _ (hc_S y)))
    · by_cases hy0 : y = 0
      · subst hy0; simp only [φfun, ↓reduceIte, hx0]
        exact adj_zero_groupAnnihilatorGraph (hC₂_ne0 _ (hgmem _ (hc_S x)))
      · simp only [φfun, hx0, hy0, ↓reduceIte]
        exact hC₂_clq (hgmem _ (hc_S x)) (hgmem _ (hc_S y))
          (fun heq ↦ hc_adj x y hx0 hy0 hxy (hginj (hc_S x) (hc_S y) heq))
  refine ⟨hab, hab', ⟨φfun, hφ_hom⟩, fun x ↦ ?_, by simp [φfun, ha0, hga], by simp [φfun, hb0, hgb]⟩
  change φfun x = 0 ↔ x = 0
  by_cases hx0 : x = 0
  · simp [φfun, hx0]
  · simp only [φfun, hx0, ↓reduceIte, iff_false]; exact hC₂_ne0 _ (hgmem _ (hc_S x))

private theorem zeroPreserving_of_anchor_coloring {p k l : ℕ} {α : Type*}
    {S : Finset α} {C₂ W : Finset (ZMod (p ^ l))} {a b : ZMod (p ^ k)} {a' b' : ZMod (p ^ l)}
    (hab : (groupAnnihilatorGraph (ZMod (p ^ k))).Adj a b)
    (hab' : (groupAnnihilatorGraph (ZMod (p ^ l))).Adj a' b')
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (ha'0 : a' ≠ 0) (hC₂_ne0 : ∀ z ∈ C₂, z ≠ 0)
    (hC₂_clq :
      (groupAnnihilatorGraph (ZMod (p ^ l))).IsClique (C₂ : Set (ZMod (p ^ l))))
    (ha'_W : ∀ z ∈ W, (groupAnnihilatorGraph (ZMod (p ^ l))).Adj a' z)
    {c : ZMod (p ^ k) → α} {g : α → ZMod (p ^ l)} (hc_S : ∀ x, c x ∈ S)
    (hc_adj : ∀ x y : ZMod (p ^ k), x ≠ 0 → y ≠ 0 → x ≠ a → y ≠ a →
      (groupAnnihilatorGraph (ZMod (p ^ k))).Adj x y → c x ≠ c y)
    (hginj : Set.InjOn g S) (hg_C₂ : ∀ s ∈ S, g s ∈ C₂)
    (hg_N : ∀ y : ZMod (p ^ k), y ≠ 0 →
      (groupAnnihilatorGraph (ZMod (p ^ k))).Adj a y → g (c y) ∈ W)
    (hgb : g (c b) = b') :
    ZeroPreservingEdgeDegeneratesTo p k l a b a' b' := by
  let φfun : ZMod (p ^ k) → ZMod (p ^ l) := fun x ↦
    if x = 0 then 0 else if x = a then a' else g (c x)
  have hφ_hom : ∀ {x y : ZMod (p ^ k)},
      (groupAnnihilatorGraph (ZMod (p ^ k))).Adj x y →
      (groupAnnihilatorGraph (ZMod (p ^ l))).Adj (φfun x) (φfun y) := by
    intro x y hxy
    by_cases hx0 : x = 0
    · subst hx0; have hy0 : y ≠ 0 := hxy.ne.symm
      by_cases hya : y = a
      · subst hya; simp only [φfun, ↓reduceIte, ha0]
        exact zero_adj_groupAnnihilatorGraph ha'0
      · simp only [φfun, ↓reduceIte, hy0, hya]
        exact zero_adj_groupAnnihilatorGraph (hC₂_ne0 _ (hg_C₂ _ (hc_S y)))
    · by_cases hy0 : y = 0
      · subst hy0
        by_cases hxa : x = a
        · subst hxa; simp only [φfun, ↓reduceIte, ha0]
          exact adj_zero_groupAnnihilatorGraph ha'0
        · simp only [φfun, ↓reduceIte, hx0, hxa]
          exact adj_zero_groupAnnihilatorGraph (hC₂_ne0 _ (hg_C₂ _ (hc_S x)))
      · by_cases hxa : x = a
        · subst hxa; simp only [φfun, ha0, ↓reduceIte, hy0, hxy.ne.symm]
          exact ha'_W _ (hg_N y hy0 hxy)
        · by_cases hya : y = a
          · subst hya; simp only [φfun, ha0, ↓reduceIte, hx0, hxa]
            exact (ha'_W _ (hg_N x hx0 hxy.symm)).symm
          · simp only [φfun, hx0, hy0, hxa, hya, ↓reduceIte]
            exact hC₂_clq (hg_C₂ _ (hc_S x)) (hg_C₂ _ (hc_S y))
              (fun heq ↦ hc_adj x y hx0 hy0 hxa hya hxy (hginj (hc_S x) (hc_S y) heq))
  refine ⟨hab, hab', ⟨φfun, hφ_hom⟩, fun x ↦ ?_, by simp [φfun, ha0],
    by simp [φfun, hb0, hab.ne.symm, hgb]⟩
  change φfun x = 0 ↔ x = 0
  by_cases hx0 : x = 0
  · simp [φfun, hx0]
  · by_cases hxa : x = a
    · simp [φfun, hxa, ha0, ha'0]
    · simp only [φfun, hx0, hxa, ↓reduceIte, iff_false]; exact hC₂_ne0 _ (hg_C₂ _ (hc_S x))

private theorem zeroPreservingEdgeDegeneratesTo_of_le_aux {p k l r s r' s' : ℕ}
    (hp : p.Prime) (hkl : k ≤ l) (hr : r < k) (hs : s < k) (hr' : r' < l) (hs' : s' < l)
    {a b : ZMod (p ^ k)} {a' b' : ZMod (p ^ l)}
    (ha : a ∈ cyclicOrbit p k r) (hb : b ∈ cyclicOrbit p k s)
    (ha' : a' ∈ cyclicOrbit p l r') (hb' : b' ∈ cyclicOrbit p l s')
    (hab : (groupAnnihilatorGraph (ZMod (p ^ k))).Adj a b)
    (hab' : (groupAnnihilatorGraph (ZMod (p ^ l))).Adj a' b')
    (hrr' : r ≤ r') (hr's' : r' ≤ s') :
    ZeroPreservingEdgeDegeneratesTo p k l a b a' b' := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have ha_exp := (mem_cyclicOrbit_iff_cyclicOrbitExp_eq hp hr.le).mp ha
  have hb_exp := (mem_cyclicOrbit_iff_cyclicOrbitExp_eq hp hs.le).mp hb
  have ha'_exp := (mem_cyclicOrbit_iff_cyclicOrbitExp_eq hp hr'.le).mp ha'
  have hb'_exp := (mem_cyclicOrbit_iff_cyclicOrbitExp_eq hp hs'.le).mp hb'
  have ha_ne0 : a ≠ 0 := (cyclicOrbitExp_lt_iff_ne_zero hp).mp (by omega)
  have hb_ne0 : b ≠ 0 := (cyclicOrbitExp_lt_iff_ne_zero hp).mp (by omega)
  have ha'_ne0 : a' ≠ 0 := (cyclicOrbitExp_lt_iff_ne_zero hp).mp (by omega)
  have hb'_ne0 : b' ≠ 0 := (cyclicOrbitExp_lt_iff_ne_zero hp).mp (by omega)
  have hab_sum := ((groupAnnihilatorGraph_adj_iff_cyclicOrbitExp hp).mp hab).2
  have hab'_sum := ((groupAnnihilatorGraph_adj_iff_cyclicOrbitExp hp).mp hab').2
  obtain ⟨C₂, hC₂_ne0, hC₂_clq, hY_sub_C₂, hC₂_card⟩ :=
    exists_max_nonzero_clique hp (by omega) a'
  have hω_le : (if Even k then p ^ (k / 2) - 1 else p ^ (k / 2)) ≤ C₂.card := by
    rw [hC₂_card]
    have hpow_le : p ^ (k / 2) ≤ p ^ (l / 2) :=
      Nat.pow_le_pow_right hp.pos (Nat.div_le_div_right hkl)
    by_cases hek : Even k <;> by_cases hel : Even l
    · simp only [hek, hel, ↓reduceIte]; exact Nat.sub_le_sub_right hpow_le 1
    · simp only [hek, hel, ↓reduceIte]; exact (Nat.sub_le _ 1).trans hpow_le
    · simp only [hek, hel, ↓reduceIte]
      have hdiv_lt : k / 2 < l / 2 := by
        obtain ⟨t, rfl⟩ := hel; have ⟨m, hm⟩ := Nat.not_even_iff_odd.mp hek; omega
      have := Nat.pow_lt_pow_right hp.one_lt hdiv_lt; omega
    · simp only [hek, hel, ↓reduceIte]; exact hpow_le
  by_cases hr'_ge : l ≤ 2 * r'
  · obtain ⟨S, c, hS_card, hc_S, -, hc_adj⟩ := exists_nonzero_coloring hp (by omega : 2 ≤ k)
    have hcab : c a ≠ c b := hc_adj a b ha_ne0 hb_ne0 hab
    obtain ⟨g, hginj, hgmem, hge⟩ := exists_injOn_extend
      (U := ({c a, c b} : Finset _)) (g₀ := fun z ↦ if z = c a then a' else b')
      (fun z hz ↦ (Finset.mem_insert.mp hz).elim (· ▸ hc_S a)
        (fun h ↦ Finset.mem_singleton.mp h ▸ hc_S b))
      (hS_card.symm ▸ hω_le)
      (fun x hx y hy hxy ↦ by
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · rfl
        · exact absurd hxy (by simpa [hcab.symm] using hab'.ne)
        · exact absurd hxy (by simpa [hcab.symm] using hab'.ne.symm)
        · rfl)
      (fun x hx ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · simpa using hY_sub_C₂ a' ha'_ne0 (by omega)
        · simpa [hcab.symm] using hY_sub_C₂ b' hb'_ne0 (by omega)) a'
    exact zeroPreserving_of_clique_coloring hab hab' ha_ne0 hb_ne0 hC₂_ne0 hC₂_clq hc_S hc_adj
      hginj hgmem (by simpa using hge (c a) (by simp))
      (by simpa [hcab.symm] using hge (c b) (by simp))
  · let W : Finset (ZMod (p ^ l)) :=
      Finset.univ.filter fun z : ZMod (p ^ l) ↦ z ≠ 0 ∧ l - r' ≤ cyclicOrbitExp p l z
    have hW_sub_C₂ : W ⊆ C₂ := fun z hz ↦ by
      have ⟨hz0, _⟩ := (Finset.mem_filter.mp hz).2; exact hY_sub_C₂ z hz0 (by omega)
    have hW_card : W.card = p ^ r' - 1 := card_nonzero_orbitExp_ge hp hr'.le
    have hb'_W : b' ∈ W := Finset.mem_filter.mpr ⟨Finset.mem_univ b', hb'_ne0, by omega⟩
    have ha'_adj_W : ∀ z ∈ W, (groupAnnihilatorGraph (ZMod (p ^ l))).Adj a' z :=
      fun z hz ↦ by
        have ⟨_, _⟩ := (Finset.mem_filter.mp hz).2
        exact (groupAnnihilatorGraph_adj_iff_cyclicOrbitExp hp).mpr
          ⟨fun h ↦ by subst h; omega, by omega⟩
    by_cases hr_lt : 2 * r < k
    · let Na : Finset (ZMod (p ^ k)) :=
        Finset.univ.filter fun x : ZMod (p ^ k) ↦ x ≠ 0 ∧ k - r ≤ cyclicOrbitExp p k x
      have hb_Na : b ∈ Na := Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb_ne0, by omega⟩
      have hNa_le_W : Na.card ≤ W.card := by
        rw [card_nonzero_orbitExp_ge hp hr.le, hW_card]
        exact Nat.sub_le_sub_right (Nat.pow_le_pow_right hp.pos hrr') 1
      obtain ⟨gW, hgW_inj, hgW_mem, hgW_b⟩ := exists_injOn_extend (U := {b}) (S := Na) (C := W)
        (Finset.singleton_subset_iff.mpr hb_Na) hNa_le_W (g₀ := fun _ ↦ b')
        (by rw [Finset.coe_singleton]; exact Set.injOn_singleton _ _) (fun _ _ ↦ hb'_W) b'
      obtain ⟨S, c, hS_card, hc_S, hc_Y₁, hc_adj⟩ := exists_nonzero_coloring hp (by omega : 2 ≤ k)
      have hc_Na : ∀ x ∈ Na, c x = some x := fun x hx ↦ by
        have ⟨hx0, _⟩ := (Finset.mem_filter.mp hx).2; exact hc_Y₁ x hx0 (by omega)
      let NaS : Finset (Option (ZMod (p ^ k))) := Na.image some
      obtain ⟨g, hginj, hg_C₂, hg_NaS⟩ := exists_injOn_extend (U := NaS) (S := S) (C := C₂)
        (fun z hz ↦ by obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz; exact hc_Na x hx ▸ hc_S x)
        (hS_card.symm ▸ hω_le) (g₀ := fun z ↦ z.elim a' gW)
        (fun z₁ hz₁ z₂ hz₂ hEq ↦ by
          obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp hz₁
          obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_image.mp hz₂
          exact congrArg some (hgW_inj hx₁ hx₂ hEq))
        (fun z hz ↦ by
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz; exact hW_sub_C₂ (hgW_mem x hx)) a'
      exact zeroPreserving_of_anchor_coloring hab hab' ha_ne0 hb_ne0 ha'_ne0 hC₂_ne0 hC₂_clq
        ha'_adj_W hc_S (fun x y hx0 hy0 _ _ hxy ↦ hc_adj x y hx0 hy0 hxy) hginj hg_C₂
        (fun y hy0 hay ↦ by
          have hyN : y ∈ Na := Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy0, by
            have := ((groupAnnihilatorGraph_adj_iff_cyclicOrbitExp hp).mp hay).2; omega⟩
          rw [hc_Na y hyN, hg_NaS (some y) (Finset.mem_image_of_mem some hyN)]
          exact hgW_mem y hyN)
        (by rw [hc_Na b hb_Na, hg_NaS (some b) (Finset.mem_image_of_mem some hb_Na)]
            exact hgW_b b (Finset.mem_singleton_self b))
    · let Y₁ : Finset (ZMod (p ^ k)) :=
        Finset.univ.filter fun x : ZMod (p ^ k) ↦ x ≠ 0 ∧ k ≤ 2 * cyclicOrbitExp p k x
      have ha_Y₁ : a ∈ Y₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha_ne0, by omega⟩
      have hY₁_card : Y₁.card = p ^ (k / 2) - 1 := card_nonzero_cliquePart hp
      let S : Finset (Option (ZMod (p ^ k))) := insert none ((Y₁.erase a).image some)
      have hS_le_W : S.card ≤ W.card := by
        rw [Finset.card_insert_of_notMem (by simp),
          Finset.card_image_of_injective _ (Option.some_injective _),
          Finset.card_erase_of_mem ha_Y₁, hY₁_card, hW_card]
        have : 1 ≤ p ^ (k / 2) - 1 := hY₁_card ▸ Finset.card_pos.mpr ⟨a, ha_Y₁⟩
        have := Nat.pow_le_pow_right hp.pos (by omega : k / 2 ≤ r'); omega
      let c : ZMod (p ^ k) → Option (ZMod (p ^ k)) := fun x ↦
        if x ∈ Y₁.erase a then some x else none
      have hc_S : ∀ x, c x ∈ S := fun x ↦ by
        dsimp only [c, S]; split_ifs with hx
        · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem some hx)
        · exact Finset.mem_insert_self _ _
      have hc_adj : ∀ x y : ZMod (p ^ k), x ≠ 0 → y ≠ 0 → x ≠ a → y ≠ a →
          (groupAnnihilatorGraph (ZMod (p ^ k))).Adj x y → c x ≠ c y := by
        intro x y hx0 hy0 hxa hya hxy
        have hsum := ((groupAnnihilatorGraph_adj_iff_cyclicOrbitExp hp).mp hxy).2
        dsimp only [c]
        by_cases hxY : x ∈ Y₁.erase a <;> by_cases hyY : y ∈ Y₁.erase a
        · simp only [hxY, hyY, ↓reduceIte, ne_eq, Option.some.injEq]; exact hxy.ne
        · simp [hxY, hyY]
        · simp [hxY, hyY]
        · have : 2 * cyclicOrbitExp p k x < k := by
            by_contra! hge
            exact hxY (Finset.mem_erase.mpr
              ⟨hxa, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx0, hge⟩⟩)
          have : 2 * cyclicOrbitExp p k y < k := by
            by_contra! hge
            exact hyY (Finset.mem_erase.mpr
              ⟨hya, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy0, hge⟩⟩)
          omega
      obtain ⟨g, hginj, hgmem, hgb⟩ := exists_injOn_extend (U := {c b}) (S := S) (C := W)
        (Finset.singleton_subset_iff.mpr (hc_S b)) hS_le_W (g₀ := fun _ ↦ b')
        (by rw [Finset.coe_singleton]; exact Set.injOn_singleton _ _) (fun _ _ ↦ hb'_W) b'
      exact zeroPreserving_of_anchor_coloring hab hab' ha_ne0 hb_ne0 ha'_ne0 hC₂_ne0 hC₂_clq
        ha'_adj_W hc_S hc_adj hginj (fun s hs ↦ hW_sub_C₂ (hgmem s hs))
        (fun y _ _ ↦ hgmem _ (hc_S y)) (hgb (c b) (Finset.mem_singleton_self (c b)))

/-- Sufficiency for zero-preserving edge degeneration in cyclic $p$-group annihilator graphs:
if `(a, b)` is an edge of `Γ(ℤ/p^kℤ)` (`a ∈ cyclicOrbit p k r`, `b ∈ cyclicOrbit p k s`,
`r, s < k`), `(a', b')` is an edge of `Γ(ℤ/p^lℤ)` (`a' ∈ cyclicOrbit p l r'`,
`b' ∈ cyclicOrbit p l s'`, `r', s' < l`), `k ≤ l`, and `r ≤ r' ∧ s ≤ s'`, then
`ZeroPreservingEdgeDegeneratesTo p k l a b a' b'`. -/
theorem zeroPreservingEdgeDegeneratesTo_of_le {p k l r s r' s' : ℕ}
    (hp : p.Prime) (hkl : k ≤ l) (hr : r < k) (hs : s < k) (hr' : r' < l) (hs' : s' < l)
    {a b : ZMod (p ^ k)} {a' b' : ZMod (p ^ l)}
    (ha : a ∈ cyclicOrbit p k r) (hb : b ∈ cyclicOrbit p k s)
    (ha' : a' ∈ cyclicOrbit p l r') (hb' : b' ∈ cyclicOrbit p l s')
    (hab : (groupAnnihilatorGraph (ZMod (p ^ k))).Adj a b)
    (hab' : (groupAnnihilatorGraph (ZMod (p ^ l))).Adj a' b')
    (hrr' : r ≤ r') (hss' : s ≤ s') :
    ZeroPreservingEdgeDegeneratesTo p k l a b a' b' := by
  rcases le_total r' s' with hr's' | hs'r'
  · exact zeroPreservingEdgeDegeneratesTo_of_le_aux hp hkl hr hs hr' hs'
      ha hb ha' hb' hab hab' hrr' hr's'
  · obtain ⟨_, _, φ, h0, hφb, hφa⟩ := zeroPreservingEdgeDegeneratesTo_of_le_aux hp hkl hs hr hs' hr'
      hb ha hb' ha' hab.symm hab'.symm hss' hs'r'
    exact ⟨hab, hab', φ, h0, hφa, hφb⟩

/-- Exact characterization of when a pair of nonzero orbit elements `(a, b)` in `ZMod (p ^ k)` can
be mapped into `cyclicOrbit p l r'` and `cyclicOrbit p l s'` by an injective additive group
homomorphism. -/
theorem exists_injective_addMonoidHom_map_pair_iff {p k l r s r' s' : ℕ}
    (hp : p.Prime) (hr : r < k) (hs : s < k) (hr' : r' < l) (hs' : s' < l)
    {a b : ZMod (p ^ k)} (ha : a ∈ cyclicOrbit p k r) (hb : b ∈ cyclicOrbit p k s) :
    (∃ τ : ZMod (p ^ k) →+ ZMod (p ^ l),
      Function.Injective τ ∧ τ a ∈ cyclicOrbit p l r' ∧ τ b ∈ cyclicOrbit p l s') ↔
      k ≤ l ∧ r' = r + (l - k) ∧ s' = s + (l - k) := by
  constructor
  · rintro ⟨τ, hinj, hτa, hτb⟩
    obtain ⟨hkl, -⟩ := (injective_addMonoidHom_zmod_prime_pow_iff hp τ).mp hinj
    have h1 := (mem_cyclicOrbit_iff_cyclicOrbitExp_eq hp hr'.le).mp hτa
    have h2 := (mem_cyclicOrbit_iff_cyclicOrbitExp_eq hp (by omega)).mp
      (image_cyclicOrbit_subset_of_injective_addMonoidHom hp hinj ⟨a, ha, rfl⟩)
    have h3 := (mem_cyclicOrbit_iff_cyclicOrbitExp_eq hp hs'.le).mp hτb
    have h4 := (mem_cyclicOrbit_iff_cyclicOrbitExp_eq hp (by omega)).mp
      (image_cyclicOrbit_subset_of_injective_addMonoidHom hp hinj ⟨b, hb, rfl⟩)
    exact ⟨hkl, by omega, by omega⟩
  · rintro ⟨hkl, rfl, rfl⟩
    let τ := primePowShiftHom (p := p) hkl
    have hinj : Function.Injective τ :=
      (injective_addMonoidHom_zmod_prime_pow_iff hp τ).mpr
        ⟨hkl, mem_cyclicOrbit_iff.mpr ⟨1, by simpa using primePowShiftHom_one (p := p) hkl⟩⟩
    exact ⟨τ, hinj,
      image_cyclicOrbit_subset_of_injective_addMonoidHom hp hinj ⟨a, ha, rfl⟩,
      image_cyclicOrbit_subset_of_injective_addMonoidHom hp hinj ⟨b, hb, rfl⟩⟩

/-- Counterexample to necessity in zero-preserving edge degeneration on `ℤ/2^5ℤ`: `(2^4, 2^3)`
degenerates to `(2^3, 2^2)` via a zero-preserving graph homomorphism despite `4 > 3` and `3 > 2`. -/
theorem zeroPreservingEdgeDegeneratesTo_thirtyTwo_counterexample :
    ZeroPreservingEdgeDegeneratesTo 2 5 5 (2 ^ 4 : ZMod (2 ^ 5)) (2 ^ 3 : ZMod (2 ^ 5))
      (2 ^ 3 : ZMod (2 ^ 5)) (2 ^ 2 : ZMod (2 ^ 5)) := by
  have hp : Nat.Prime 2 := Nat.prime_two
  have h16 : (2 ^ 4 : ZMod (2 ^ 5)) ∈ cyclicOrbit 2 5 4 := mem_cyclicOrbit_iff.mpr ⟨1, by simp⟩
  have h8 : (2 ^ 3 : ZMod (2 ^ 5)) ∈ cyclicOrbit 2 5 3 := mem_cyclicOrbit_iff.mpr ⟨1, by simp⟩
  have h4 : (2 ^ 2 : ZMod (2 ^ 5)) ∈ cyclicOrbit 2 5 2 := mem_cyclicOrbit_iff.mpr ⟨1, by simp⟩
  have hab : (groupAnnihilatorGraph (ZMod (2 ^ 5))).Adj (2 ^ 4) (2 ^ 3) :=
    (groupAnnihilatorGraph_adj_of_mem_cyclicOrbit hp (by omega) (by omega) h16 h8).mpr
      ⟨by decide, by omega⟩
  have hab' : (groupAnnihilatorGraph (ZMod (2 ^ 5))).Adj (2 ^ 3) (2 ^ 2) :=
    (groupAnnihilatorGraph_adj_of_mem_cyclicOrbit hp (by omega) (by omega) h8 h4).mpr
      ⟨by decide, by omega⟩
  let Y : Finset (ZMod (2 ^ 5)) :=
    Finset.univ.filter fun z : ZMod (2 ^ 5) ↦ z ≠ 0 ∧ 5 ≤ 2 * cyclicOrbitExp 2 5 z
  let C : Finset (ZMod (2 ^ 5)) := insert (2 ^ 2) Y
  have h4_exp : cyclicOrbitExp 2 5 (2 ^ 2) = 2 :=
    (mem_cyclicOrbit_iff_cyclicOrbitExp_eq hp (by omega)).mp h4
  have h4_notY : (2 ^ 2 : ZMod (2 ^ 5)) ∉ Y := fun hm ↦ by
    have := (Finset.mem_filter.mp hm).2.2; omega
  have h8_Y : (2 ^ 3 : ZMod (2 ^ 5)) ∈ Y := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, by decide, by
      rw [(mem_cyclicOrbit_iff_cyclicOrbitExp_eq hp (by omega)).mp h8]; omega⟩
  have hC_card : C.card = 4 := by
    rw [Finset.card_insert_of_notMem h4_notY, card_nonzero_cliquePart hp]; decide
  have hC_ne0 : ∀ z ∈ C, z ≠ 0 := fun z hz ↦
    (Finset.mem_insert.mp hz).elim (· ▸ by decide) (fun h ↦ (Finset.mem_filter.mp h).2.1)
  have hC_clq :
      (groupAnnihilatorGraph (ZMod (2 ^ 5))).IsClique (C : Set (ZMod (2 ^ 5))) := by
    intro u hu v hv hne
    rcases Finset.mem_insert.mp hu with rfl | huY <;> rcases Finset.mem_insert.mp hv with rfl | hvY
    · exact absurd rfl hne
    · have := (Finset.mem_filter.mp hvY).2.2
      exact (groupAnnihilatorGraph_adj_iff_cyclicOrbitExp hp).mpr ⟨hne, by omega⟩
    · have := (Finset.mem_filter.mp huY).2.2
      exact (groupAnnihilatorGraph_adj_iff_cyclicOrbitExp hp).mpr ⟨hne, by omega⟩
    · exact isClique_cyclicOrbitExp_ge hp
        (Finset.mem_filter.mp huY).2.2 (Finset.mem_filter.mp hvY).2.2 hne
  obtain ⟨S, c, hS_card, hc_S, -, hc_adj⟩ := exists_nonzero_coloring (p := 2) (k := 5) hp (by omega)
  have hcab : c (2 ^ 4) ≠ c (2 ^ 3) := hc_adj _ _ (by decide) (by decide) hab
  obtain ⟨g, hginj, hgmem, hge⟩ := exists_injOn_extend
    (U := ({c (2 ^ 4), c (2 ^ 3)} : Finset _)) (S := S) (C := C)
    (fun z hz ↦ (Finset.mem_insert.mp hz).elim (· ▸ hc_S _)
      (fun h ↦ Finset.mem_singleton.mp h ▸ hc_S _))
    (by rw [hS_card, hC_card]; decide) (g₀ := fun z ↦ if z = c (2 ^ 4) then 2 ^ 3 else 2 ^ 2)
    (fun x hx y hy hxy ↦ by
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · rfl
      · exact absurd hxy (by simpa [hcab.symm] using hab'.ne)
      · exact absurd hxy (by simpa [hcab.symm] using hab'.ne.symm)
      · rfl)
    (fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · simpa only [↓reduceIte] using Finset.mem_insert_of_mem (b := (2 ^ 2 : ZMod (2 ^ 5))) h8_Y
      · simpa only [hcab.symm, ↓reduceIte] using Finset.mem_insert_self (2 ^ 2) Y) (2 ^ 2)
  exact zeroPreserving_of_clique_coloring hab hab' (by decide) (by decide) hC_ne0 hC_clq hc_S hc_adj
    hginj hgmem (by rw [hge (c (2 ^ 4)) (by simp), ite_eq_left rfl])
    (by rw [hge (c (2 ^ 3)) (by simp), ite_eq_right hcab.symm])

/-- Non-edge target counterexample: `(2^1, 2^2)` is an edge in `Γ(ℤ/2^3ℤ)`, yet does not
degenerate to `(2^1, 2^2)` in `Γ(ℤ/2^5ℤ)` because `1 + 2 < 5`. -/
theorem not_zeroPreservingEdgeDegeneratesTo_eight_thirtyTwo :
    (groupAnnihilatorGraph (ZMod (2 ^ 3))).Adj (2 ^ 1) (2 ^ 2) ∧
      ¬ ZeroPreservingEdgeDegeneratesTo 2 3 5 (2 ^ 1) (2 ^ 2) (2 ^ 1) (2 ^ 2) := by
  have hp : Nat.Prime 2 := Nat.prime_two
  have h1_3 : (2 ^ 1 : ZMod (2 ^ 3)) ∈ cyclicOrbit 2 3 1 := mem_cyclicOrbit_iff.mpr ⟨1, by simp⟩
  have h2_3 : (2 ^ 2 : ZMod (2 ^ 3)) ∈ cyclicOrbit 2 3 2 := mem_cyclicOrbit_iff.mpr ⟨1, by simp⟩
  have h1_5 : (2 ^ 1 : ZMod (2 ^ 5)) ∈ cyclicOrbit 2 5 1 := mem_cyclicOrbit_iff.mpr ⟨1, by simp⟩
  have h2_5 : (2 ^ 2 : ZMod (2 ^ 5)) ∈ cyclicOrbit 2 5 2 := mem_cyclicOrbit_iff.mpr ⟨1, by simp⟩
  refine ⟨(groupAnnihilatorGraph_adj_of_mem_cyclicOrbit hp (by omega) (by omega) h1_3 h2_3).mpr
    ⟨by decide, by omega⟩, fun h ↦ ?_⟩
  have := (groupAnnihilatorGraph_adj_of_mem_cyclicOrbit hp (by omega) (by omega) h1_5 h2_5).mp h.2.1
  omega

end ZeroPreservingEdgeDegeneration

/-! ### 3. Thresholdness, Conjugate Degree Diagrams, and Laplacian Spectra -/

section ThresholdAndSpectrum

/-- For prime `p` and `1 ≤ k`, `Γ(ℤ/p^kℤ)` equals
`SimpleGraph.weightedThresholdGraph (cyclicOrbitExp p k) (k - 1)`. -/
theorem groupAnnihilatorGraph_eq_weightedThresholdGraph {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    groupAnnihilatorGraph (ZMod (p ^ k)) =
      SimpleGraph.weightedThresholdGraph (cyclicOrbitExp p k) (k - 1) := by
  ext u v
  rw [groupAnnihilatorGraph_adj_iff_cyclicOrbitExp hp, SimpleGraph.weightedThresholdGraph_adj]
  exact and_congr_right fun _ ↦ by omega

/-- For any prime `p` and `k : ℕ`, `Γ(ℤ/p^kℤ)` is a threshold graph. -/
theorem isThresholdGraph_groupAnnihilatorGraph {p k : ℕ} (hp : p.Prime) :
    (groupAnnihilatorGraph (ZMod (p ^ k))).IsThresholdGraph := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
    rw [show groupAnnihilatorGraph (ZMod (p ^ 0)) = ⊥ by
      ext u v; rw [Subsingleton.elim u v, SimpleGraph.bot_adj]
      exact iff_false_intro (groupAnnihilatorGraph (ZMod (p ^ 0))).irrefl]
    exact SimpleGraph.isThresholdGraph_bot
  · rw [groupAnnihilatorGraph_eq_weightedThresholdGraph hp hk]
    exact SimpleGraph.isThresholdGraph_weightedThresholdGraph_nat (cyclicOrbitExp p k) (k - 1)

/-- For prime `p` and `1 ≤ k`, the top row of the transposed degree diagram of `Γ(ℤ/p^kℤ)` has
length `p ^ k`. -/
theorem rowLen_zero_transpose_degreeDiagram_groupAnnihilatorGraph {p k : ℕ} [NeZero p]
    (hp : p.Prime) (hk : 1 ≤ k) :
    (degreeDiagram (groupAnnihilatorGraph (ZMod (p ^ k)))).transpose.rowLen 0 = p ^ k := by
  rw [YoungDiagram.rowLen_transpose, colLen_degreeDiagram]
  have h1 : 1 < p ^ k :=
    hp.one_lt.trans_le ((pow_one p).symm.le.trans (Nat.pow_le_pow_right hp.pos hk))
  have : Nontrivial (ZMod (p ^ k)) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rw [ZMod.card]; omega)
  have hfilt : (Finset.univ.filter fun v : ZMod (p ^ k) ↦
      1 ≤ (groupAnnihilatorGraph (ZMod (p ^ k))).degree v) = Finset.univ := by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rw [Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, SimpleGraph.degree_pos]
    intro hiso
    by_cases hv : v = 0
    · subst hv; obtain ⟨w, hw⟩ := exists_ne (0 : ZMod (p ^ k))
      exact hiso w (zero_adj_groupAnnihilatorGraph hw)
    · exact hiso 0 (adj_zero_groupAnnihilatorGraph hv)
  rw [hfilt, Finset.card_univ, ZMod.card]

private theorem degree_ge_iff_orbitExp_ge {p k : ℕ} [NeZero p] (hp : p.Prime) (hk : 1 ≤ k)
    (j : ℕ) (hj : j < p ^ k - 1) :
    ∃ i ≤ k, ∀ v : ZMod (p ^ k),
      j + 1 ≤ (groupAnnihilatorGraph (ZMod (p ^ k))).degree v ↔
        i ≤ cyclicOrbitExp p k v := by
  classical
  let f : ℕ → ℕ := fun m ↦ if 2 * m < k then p ^ m else p ^ m - 1
  have hf_mono : Monotone f := fun a b hab ↦ by
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · have := Nat.pow_lt_pow_right hp.one_lt hlt; dsimp only [f]; split_ifs <;> omega
  have hex : ∃ m : ℕ, j + 1 ≤ f m :=
    ⟨k, by dsimp only [f]; rw [ite_eq_right (by omega)]; omega⟩
  refine ⟨Nat.find hex, Nat.find_min' hex
      (by dsimp only [f]; rw [ite_eq_right (by omega)]; omega), fun v ↦ ?_⟩
  rw [degree_groupAnnihilatorGraph_eq_ite hp v]
  exact ⟨fun hv ↦ by by_contra! hlt; exact Nat.find_min hex hlt hv,
    fun hv ↦ (Nat.find_spec hex).trans (hf_mono hv)⟩

/-- For prime `p`, `1 ≤ k`, and `j < p ^ k - 1`, the `j`-th transposed row length of the degree
diagram of `Γ(ℤ/p^kℤ)` is a prime power `p ^ i` with `i ≤ k`. -/
theorem rowLen_transpose_degreeDiagram_groupAnnihilatorGraph {p k j : ℕ} [NeZero p]
    (hp : p.Prime) (hk : 1 ≤ k) (hj : j < p ^ k - 1) :
    ∃ i ≤ k,
      (degreeDiagram (groupAnnihilatorGraph (ZMod (p ^ k)))).transpose.rowLen j = p ^ i := by
  obtain ⟨m, hm_le, hm⟩ := degree_ge_iff_orbitExp_ge hp hk j hj
  refine ⟨k - m, Nat.sub_le k m, ?_⟩
  rw [YoungDiagram.rowLen_transpose, colLen_degreeDiagram,
    show (Finset.univ.filter fun v : ZMod (p ^ k) ↦
        j + 1 ≤ (groupAnnihilatorGraph (ZMod (p ^ k))).degree v) =
        Finset.univ.filter fun v : ZMod (p ^ k) ↦ k - (k - m) ≤ cyclicOrbitExp p k v by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hm v, Nat.sub_sub_self hm_le],
    card_filter_cyclicOrbitExp_ge hp (Nat.sub_le k m)]

private theorem exists_rowLen_transpose_eq_pow {p k i : ℕ} [NeZero p] (hp : p.Prime) (hk : 1 ≤ k)
    (h : 2 < p ∨ 3 ≤ k) (hi : i ≤ k) :
    p ^ i ∈ (degreeDiagram (groupAnnihilatorGraph (ZMod (p ^ k)))).transpose.rowLens := by
  set D := (degreeDiagram (groupAnnihilatorGraph (ZMod (p ^ k)))).transpose
  have hcol0 : D.rowLens.length = p ^ k - 1 := by
    rw [YoungDiagram.length_rowLens, YoungDiagram.colLen_transpose]
    have hcard := card_eq_rowLen_zero_degreeDiagram_add_one
      (isThresholdGraph_groupAnnihilatorGraph (p := p) (k := k) hp)
      (connected_groupAnnihilatorGraph (ZMod (p ^ k)))
    rw [ZMod.card] at hcard; omega
  have hmem_of_rowLen : ∀ j < p ^ k - 1, D.rowLen j = p ^ i → p ^ i ∈ D.rowLens := fun j hj hr ↦ by
    have hlt : j < D.rowLens.length := hcol0.symm ▸ hj
    rw [← hr, ← YoungDiagram.get_rowLens (h := hlt)]; exact List.getElem_mem hlt
  have hpk2 : 2 ≤ p ^ k :=
    hp.two_le.trans ((pow_one p).symm.le.trans (Nat.pow_le_pow_right hp.pos hk))
  let f : ℕ → ℕ := fun m ↦ if 2 * m < k then p ^ m else p ^ m - 1
  have hf_mono : Monotone f := fun a b hab ↦ by
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · have := Nat.pow_lt_pow_right hp.one_lt hlt; dsimp only [f]; split_ifs <;> omega
  have hf_strict : ∀ a b, a < b → b ≤ k → f a < f b := fun a b hab hb ↦
    lt_of_le_of_ne (hf_mono hab.le) fun heq ↦
      hab.ne (degreeFormula_injOn hp h (hab.le.trans hb) hb heq)
  rcases eq_or_lt_of_le hi with rfl | hi_lt
  · exact hmem_of_rowLen 0 (by omega)
      (rowLen_zero_transpose_degreeDiagram_groupAnnihilatorGraph hp hk)
  · set m := k - i; have hm_le : m ≤ k := Nat.sub_le k i
    have hfm_pos : 1 ≤ f m :=
      (show 1 ≤ f 0 by dsimp only [f]; rw [ite_eq_left (by omega), pow_zero]).trans
        (hf_mono (Nat.zero_le m))
    have hfm_lt : f m - 1 < p ^ k - 1 := by
      have hfk : f k = p ^ k - 1 := by dsimp only [f]; rw [ite_eq_right (by omega)]
      have := hf_mono hm_le; omega
    refine hmem_of_rowLen (f m - 1) hfm_lt ?_
    rw [YoungDiagram.rowLen_transpose, colLen_degreeDiagram,
      show (Finset.univ.filter fun v : ZMod (p ^ k) ↦
          f m - 1 + 1 ≤ (groupAnnihilatorGraph (ZMod (p ^ k))).degree v) =
          Finset.univ.filter fun v : ZMod (p ^ k) ↦ k - i ≤ cyclicOrbitExp p k v by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.sub_add_cancel hfm_pos,
          degree_groupAnnihilatorGraph_eq_ite hp v]
        change f m ≤ f (cyclicOrbitExp p k v) ↔ m ≤ cyclicOrbitExp p k v
        exact ⟨fun hle ↦ by
          by_contra! hlt
          have := hf_strict (cyclicOrbitExp p k v) m hlt hm_le; omega, fun hle ↦ hf_mono hle⟩,
      card_filter_cyclicOrbitExp_ge hp hi]

/-- Laplacian spectrum of `Γ(ℤ/p^kℤ)`: for prime `p`, `1 ≤ k`, and `2 < p ∨ 3 ≤ k`,
`spectrum ℝ (lapMatrix ℝ) = insert 0 ((fun i ↦ ((p ^ i : ℕ) : ℝ)) '' Set.Iic k)`. -/
theorem spectrum_lapMatrix_groupAnnihilatorGraph {p k : ℕ} [NeZero p] (hp : p.Prime)
    (hk : 1 ≤ k) (h : 2 < p ∨ 3 ≤ k) :
    spectrum ℝ ((groupAnnihilatorGraph (ZMod (p ^ k))).lapMatrix ℝ) =
      insert (0 : ℝ) ((fun i : ℕ ↦ ((p ^ i : ℕ) : ℝ)) '' Set.Iic k) := by
  rw [spectrum_lapMatrix_of_isThresholdGraph
    (isThresholdGraph_groupAnnihilatorGraph (p := p) (k := k) hp)]
  set D := (degreeDiagram (groupAnnihilatorGraph (ZMod (p ^ k)))).transpose
  have hlen : D.rowLens.length = p ^ k - 1 := by
    rw [YoungDiagram.length_rowLens, YoungDiagram.colLen_transpose]
    have hcard := card_eq_rowLen_zero_degreeDiagram_add_one
      (isThresholdGraph_groupAnnihilatorGraph (p := p) (k := k) hp)
      (connected_groupAnnihilatorGraph (ZMod (p ^ k)))
    rw [ZMod.card] at hcard; omega
  ext x
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, Set.mem_insert_iff,
    Set.mem_image, Set.mem_Iic]
  refine or_congr Iff.rfl ⟨fun ⟨d, hd, hx⟩ ↦ ?_, fun ⟨i, hi, hx⟩ ↦
    ⟨p ^ i, exists_rowLen_transpose_eq_pow hp hk h hi, hx⟩⟩
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hd
  rw [YoungDiagram.get_rowLens (h := hj)] at hx
  obtain ⟨i, hi, hrow⟩ := rowLen_transpose_degreeDiagram_groupAnnihilatorGraph hp hk (hlen ▸ hj)
  exact ⟨i, hi, by rw [← hx, hrow]⟩

/-- On `ℤ/2ℤ`, `1` is not a Laplacian eigenvalue of `Γ(ℤ/2ℤ)` (whose spectrum is `{0, 2}`). -/
theorem one_notMem_spectrum_lapMatrix_groupAnnihilatorGraph_two :
    (1 : ℝ) ∉ spectrum ℝ ((groupAnnihilatorGraph (ZMod (2 ^ 1))).lapMatrix ℝ) := by
  rw [spectrum_lapMatrix_of_isThresholdGraph
    (isThresholdGraph_groupAnnihilatorGraph (p := 2) (k := 1) Nat.prime_two)]
  simp only [Set.mem_union, Set.mem_singleton_iff, one_ne_zero, Set.mem_ofPred_eq, false_or]
  rintro ⟨d, hd, hd1⟩
  have hd_eq : d = 1 := by exact_mod_cast hd1
  subst hd_eq
  obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hd
  have hlen : (degreeDiagram
      (groupAnnihilatorGraph (ZMod (2 ^ 1)))).transpose.rowLens.length = 1 := by
    rw [YoungDiagram.length_rowLens, YoungDiagram.colLen_transpose]
    have hcard := card_eq_rowLen_zero_degreeDiagram_add_one
      (isThresholdGraph_groupAnnihilatorGraph (p := 2) (k := 1) Nat.prime_two)
      (connected_groupAnnihilatorGraph (ZMod (2 ^ 1)))
    rw [ZMod.card] at hcard; omega
  have hj0 : j = 0 := by omega
  subst hj0
  rw [YoungDiagram.get_rowLens (h := hj),
    rowLen_zero_transpose_degreeDiagram_groupAnnihilatorGraph Nat.prime_two le_rfl] at hget
  omega

/-- On `ℤ/4ℤ`, `2` is not a Laplacian eigenvalue of `Γ(ℤ/4ℤ)` (whose spectrum is `{0, 1, 4}`). -/
theorem two_notMem_spectrum_lapMatrix_groupAnnihilatorGraph_four :
    (2 : ℝ) ∉ spectrum ℝ ((groupAnnihilatorGraph (ZMod (2 ^ 2))).lapMatrix ℝ) := by
  rw [spectrum_lapMatrix_of_isThresholdGraph
    (isThresholdGraph_groupAnnihilatorGraph (p := 2) (k := 2) Nat.prime_two)]
  simp only [Set.mem_union, Set.mem_singleton_iff, OfNat.ofNat_ne_zero, Set.mem_ofPred_eq, false_or]
  rintro ⟨d, hd, hd2⟩
  have hd_eq : d = 2 := by exact_mod_cast hd2
  subst hd_eq
  obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hd
  rw [YoungDiagram.get_rowLens (h := hj), YoungDiagram.rowLen_transpose,
    colLen_degreeDiagram] at hget
  have hdeg : ∀ v : ZMod (2 ^ 2),
      (groupAnnihilatorGraph (ZMod (2 ^ 2))).degree v = if v = 0 then 3 else 1 := by
    intro v; rw [degree_groupAnnihilatorGraph_eq_ite Nat.prime_two v]
    by_cases hv : v = 0
    · subst hv; rw [cyclicOrbitExp_zero]; decide
    · have hlt := (cyclicOrbitExp_lt_iff_ne_zero Nat.prime_two).mpr hv
      simp only [hv, ↓reduceIte]
      have : cyclicOrbitExp 2 2 v = 0 ∨ cyclicOrbitExp 2 2 v = 1 := by omega
      rcases this with h | h <;> rw [h] <;> decide
  rcases eq_or_ne j 0 with rfl | hj0
  · have hfilt : (Finset.univ.filter fun v : ZMod (2 ^ 2) ↦
        0 + 1 ≤ (groupAnnihilatorGraph (ZMod (2 ^ 2))).degree v) = Finset.univ := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, hdeg v]
      split_ifs <;> omega
    rw [hfilt, Finset.card_univ, ZMod.card] at hget; omega
  · have hle : (Finset.univ.filter fun v : ZMod (2 ^ 2) ↦
        j + 1 ≤ (groupAnnihilatorGraph (ZMod (2 ^ 2))).degree v) ⊆ {0} := by
      intro v hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hdeg v] at hv
      simp only [Finset.mem_singleton]; by_contra hv0; rw [ite_eq_right hv0] at hv; omega
    have hcard := Finset.card_le_card hle; rw [Finset.card_singleton] at hcard; omega

/-- Exact characterization of when the Laplacian spectrum of `Γ(ℤ/p^kℤ)` equals
`{0, 1, p, ..., p ^ k}`: for prime `p` and `1 ≤ k`, this holds iff
`¬ (p = 2 ∧ (k = 1 ∨ k = 2))`. -/
theorem spectrum_lapMatrix_groupAnnihilatorGraph_eq_iff {p k : ℕ} [NeZero p] (hp : p.Prime)
    (hk : 1 ≤ k) :
    spectrum ℝ ((groupAnnihilatorGraph (ZMod (p ^ k))).lapMatrix ℝ) =
      insert (0 : ℝ) ((fun i : ℕ ↦ ((p ^ i : ℕ) : ℝ)) '' Set.Iic k) ↔
      ¬ (p = 2 ∧ (k = 1 ∨ k = 2)) := by
  constructor
  · rintro heq ⟨rfl, rfl | rfl⟩
    · exact one_notMem_spectrum_lapMatrix_groupAnnihilatorGraph_two
        (heq.symm ▸ Set.mem_insert_of_mem 0 ⟨0, by simp, by norm_num⟩)
    · exact two_notMem_spectrum_lapMatrix_groupAnnihilatorGraph_four
        (heq.symm ▸ Set.mem_insert_of_mem 0 ⟨1, by simp, by norm_num⟩)
  · intro hnot
    exact spectrum_lapMatrix_groupAnnihilatorGraph hp hk (by have := hp.two_le; omega)

end ThresholdAndSpectrum

/-- Any finite abelian $p$-group of rank `1` (isomorphic to `ZMod (p ^ k)` for prime `p`) has
a threshold group-annihilator graph. -/
theorem isThresholdGraph_groupAnnihilatorGraph_of_addEquiv_zmod {G : Type*} [AddCommGroup G]
    {p k : ℕ} (hp : p.Prime) (e : G ≃+ ZMod (p ^ k)) :
    (groupAnnihilatorGraph G).IsThresholdGraph :=
  (toGroupAnnihilatorGraphIso e).isThresholdGraph_iff.mpr
    (isThresholdGraph_groupAnnihilatorGraph hp)

end Papers.arxiv_2205_08795
