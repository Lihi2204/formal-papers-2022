module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Burrell, William Cocke, Ryan
   McCulloch, "On groups with few subgroups not in the Chermak-Delgado lattice",
   arXiv:2211.14910, https://arxiv.org/abs/2211.14910, DOI:
   https://doi.org/10.1007/s40598-023-00237-2. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Finite.ChermakDelgado.Basic
public import PaperLib.GroupTheory.Finite.ChermakDelgado.Lattice
public import PaperLib.GroupTheory.Finite.ChermakDelgado.ProductHeight
public import TauCeti.GroupTheory.SpecificGroups.KleinFour

import PaperLib.GroupTheory.Finite.ChermakDelgado.Subnormality
import PaperLib.GroupTheory.SpecificGroups.DihedralSubgroup
import TauCeti.GroupTheory.SpecificGroups.Cyclic.Subgroups

/-!
# The Chermak–Delgado Complement Count $\delta_{\mathcal{CD}}(G)$

Foundational definition, basic API, abelian characterization, cyclic evaluations, and small-group
evaluations for the Chermak–Delgado complement count
$\delta_{\mathcal{CD}}(G) = \lvert \{H \le G \mid H \notin \mathcal{CD}(G)\} \rvert$ of a finite
group $G$ (Burrell–Cocke–McCulloch, `arXiv:2211.14910v1`).

## Main declarations

- `Papers.arxiv_2211_14910.deltaCD`, `Papers.arxiv_2211_14910.deltaCD_def`: number of subgroups
  of a finite group $G$ not lying in the Chermak–Delgado lattice $\mathcal{CD}(G)$.
- `Papers.arxiv_2211_14910.deltaCD_congr`: isomorphism invariance of $\delta_{\mathcal{CD}}(G)$.
- `Papers.arxiv_2211_14910.deltaCD_add_natCard_chermakDelgado`,
  `Papers.arxiv_2211_14910.deltaCD_add_one_le_card_subgroups`,
  `Papers.arxiv_2211_14910.deltaCD_eq_zero_iff`,
  `Papers.arxiv_2211_14910.deltaCD_pos_iff`: partition identity
  $\delta_{\mathcal{CD}}(G) + \lvert \mathcal{CD}(G) \rvert = \lvert \mathrm{Sub}(G) \rvert$ and
  positivity/vanishing criteria.
- `Papers.arxiv_2211_14910.natCard_le_deltaCD_of_subset`,
  `Papers.arxiv_2211_14910.card_le_deltaCD_of_forall_not_isChermakDelgado`: witness lower-bound
  API for sets and finsets of subgroups outside $\mathcal{CD}(G)$.
- `Papers.arxiv_2211_14910.deltaCD_add_one_of_isMulCommutative`,
  `Papers.arxiv_2211_14910.deltaCD_eq_card_subgroups_sub_one_of_isMulCommutative`: abelian
  formula $\delta_{\mathcal{CD}}(G) = \lvert \mathrm{Sub}(G) \rvert - 1$.
- `Papers.arxiv_2211_14910.deltaCD_isCyclic_prime_pow`,
  `Papers.arxiv_2211_14910.deltaCD_multiplicative_zmod_prime_pow`,
  `Papers.arxiv_2211_14910.surjective_deltaCD_cyclic_two_pow`,
  `Papers.arxiv_2211_14910.deltaCD_isCyclic_prime_mul_prime`: evaluations on cyclic groups of
  order $p^k$ and $p q$ ($p \neq q$ primes) and surjectivity of $\delta_{\mathcal{CD}}$ onto
  $\mathbb{N}$.
- `Papers.arxiv_2211_14910.deltaCD_isKleinFour`,
  `Papers.arxiv_2211_14910.deltaCD_zmod_two_prod_zmod_two`,
  `Papers.arxiv_2211_14910.deltaCD_perm_fin_three`: evaluations $\delta_{\mathcal{CD}}(V_4) = 4$
  and $\delta_{\mathcal{CD}}(S_3) = 5$.

## Source correspondence

- `main.tex` (lines 35–41, `arXiv:2211.14910v1`):
  - Definition of $m_G$, $m^*(G)$, $\mathcal{CD}(G)$, and $\delta_{\mathcal{CD}}(G)$:
    `deltaCD`, `deltaCD_def`, `deltaCD_congr`, `deltaCD_add_natCard_chermakDelgado`,
    `deltaCD_eq_zero_iff`.
  - Surjectivity of $\delta_{\mathcal{CD}}$ on cyclic groups (`main.tex` line 39):
    `deltaCD_isCyclic_prime_pow`, `deltaCD_multiplicative_zmod_prime_pow`,
    `surjective_deltaCD_cyclic_two_pow`.
  - Small-group evaluations (`main.tex` lines 48–62): `deltaCD_isCyclic_prime_mul_prime`,
    `deltaCD_isKleinFour`, `deltaCD_zmod_two_prod_zmod_two`, `deltaCD_perm_fin_three`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_14910

/-! ### 1. Definition, Partition Identity, and Witness Bounds -/

section Basic

variable (G : Type*) [Group G] [Finite G]

/-- The **Chermak–Delgado complement count** $\delta_{\mathcal{CD}}(G)$ of a finite group $G$:
the number of subgroups of $G$ not belonging to the Chermak–Delgado lattice $\mathcal{CD}(G)$. -/
noncomputable def deltaCD : ℕ :=
  Nat.card {H : Subgroup G // ¬ H.IsChermakDelgado}

/-- Definitional expansion of `deltaCD`. -/
theorem deltaCD_def :
    deltaCD G = Nat.card {H : Subgroup G // ¬ H.IsChermakDelgado} := by
  rfl

/-- Partition of the subgroup lattice into $\mathcal{CD}(G)$ and its complement:
$\delta_{\mathcal{CD}}(G) + \lvert \mathcal{CD}(G) \rvert = \lvert \mathrm{Sub}(G) \rvert$. -/
theorem deltaCD_add_natCard_chermakDelgado :
    deltaCD G + Nat.card (ChermakDelgado G) = Nat.card (Subgroup G) := by
  classical
  have hfinSub : Finite (Subgroup G) :=
    Finite.of_injective (fun H : Subgroup G ↦ (H : Set G)) SetLike.coe_injective
  let e₁ : ChermakDelgado G ≃ {H : Subgroup G // H.IsChermakDelgado} :=
    { toFun := fun H ↦ ⟨H.toSubgroup, H.isChermakDelgado⟩
      invFun := fun H ↦ ⟨H.1, H.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let e₂ : {H : Subgroup G // ¬ H.IsChermakDelgado} ⊕ {H : Subgroup G // H.IsChermakDelgado} ≃
      Subgroup G :=
    (Equiv.sumComm _ _).trans (Equiv.sumCompl Subgroup.IsChermakDelgado)
  rw [deltaCD_def, Nat.card_congr e₁, ← Nat.card_sum, Nat.card_congr e₂]

/-- Since $\mathcal{CD}(G)$ is nonempty, $\delta_{\mathcal{CD}}(G) + 1 \le
\lvert \mathrm{Sub}(G) \rvert$. -/
theorem deltaCD_add_one_le_card_subgroups :
    deltaCD G + 1 ≤ Nat.card (Subgroup G) := by
  have hpos : 1 ≤ Nat.card (ChermakDelgado G) := Nat.card_pos
  linarith [deltaCD_add_natCard_chermakDelgado G]

/-- Characterization of $\delta_{\mathcal{CD}}(G) = 0$: every subgroup of $G$ lies in
$\mathcal{CD}(G)$. -/
theorem deltaCD_eq_zero_iff :
    deltaCD G = 0 ↔ ∀ H : Subgroup G, H.IsChermakDelgado := by
  have hfinSub : Finite (Subgroup G) :=
    Finite.of_injective (fun H : Subgroup G ↦ (H : Set G)) SetLike.coe_injective
  rw [deltaCD_def, Finite.card_eq_zero_iff, isEmpty_subtype]
  simp only [not_not]

/-- Characterization of $0 < \delta_{\mathcal{CD}}(G)$: some subgroup of $G$ lies outside
$\mathcal{CD}(G)$. -/
theorem deltaCD_pos_iff :
    0 < deltaCD G ↔ ∃ H : Subgroup G, ¬ H.IsChermakDelgado := by
  have hfinSub : Finite (Subgroup G) :=
    Finite.of_injective (fun H : Subgroup G ↦ (H : Set G)) SetLike.coe_injective
  rw [deltaCD_def, Finite.card_pos_iff, nonempty_subtype]

variable {G}

/-- A set of subgroups of $G$ disjoint from $\mathcal{CD}(G)$ has cardinality at most
$\delta_{\mathcal{CD}}(G)$. -/
theorem natCard_le_deltaCD_of_subset {S : Set (Subgroup G)}
    (hS : ∀ H ∈ S, ¬ H.IsChermakDelgado) :
    Nat.card S ≤ deltaCD G := by
  have hfinSub : Finite (Subgroup G) :=
    Finite.of_injective (fun H : Subgroup G ↦ (H : Set G)) SetLike.coe_injective
  rw [deltaCD_def]
  exact Nat.card_le_card_of_injective
    (fun H : S ↦ (⟨H.1, hS H.1 H.2⟩ : {K : Subgroup G // ¬ K.IsChermakDelgado}))
    fun H₁ H₂ heq ↦ Subtype.ext (Subtype.mk.inj heq)

/-- A finite set of subgroups of $G$ disjoint from $\mathcal{CD}(G)$ witnesses
$\lvert S \rvert \le \delta_{\mathcal{CD}}(G)$. -/
theorem card_le_deltaCD_of_forall_not_isChermakDelgado (S : Finset (Subgroup G))
    (hS : ∀ H ∈ S, ¬ H.IsChermakDelgado) :
    S.card ≤ deltaCD G := by
  rw [← Set.ncard_coe_finset S, ← Nat.card_coe_set_eq]
  exact natCard_le_deltaCD_of_subset hS

end Basic

/-- Isomorphic finite groups have the same Chermak–Delgado complement count
$\delta_{\mathcal{CD}}$. -/
theorem deltaCD_congr {G G' : Type*} [Group G] [Finite G] [Group G'] [Finite G']
    (e : G ≃* G') :
    deltaCD G = deltaCD G' := by
  rw [deltaCD_def, deltaCD_def]
  refine Nat.card_congr (Equiv.subtypeEquiv e.mapSubgroup.toEquiv fun H ↦ ?_)
  exact not_congr (Subgroup.isChermakDelgado_map_equiv_iff e H).symm

/-! ### 2. Abelian Characterization -/

section Commutative

/-- In a finite abelian group $G$, $\delta_{\mathcal{CD}}(G) + 1 = \lvert \mathrm{Sub}(G) \rvert$.
-/
theorem deltaCD_add_one_of_isMulCommutative (G : Type*) [Group G] [Finite G]
    [IsMulCommutative G] :
    deltaCD G + 1 = Nat.card (Subgroup G) := by
  have huniq : Unique (ChermakDelgado G) :=
    { default := ⟨⊤, Subgroup.isChermakDelgado_iff_eq_top_of_isMulCommutative.mpr rfl⟩
      uniq := fun H ↦ ChermakDelgado.ext
        (Subgroup.isChermakDelgado_iff_eq_top_of_isMulCommutative.mp H.isChermakDelgado) }
  simpa only [Nat.card_unique] using deltaCD_add_natCard_chermakDelgado G

/-- In a finite abelian group $G$, $\delta_{\mathcal{CD}}(G) = \lvert \mathrm{Sub}(G) \rvert - 1$.
-/
theorem deltaCD_eq_card_subgroups_sub_one_of_isMulCommutative (G : Type*) [Group G] [Finite G]
    [IsMulCommutative G] :
    deltaCD G = Nat.card (Subgroup G) - 1 := by
  have h := deltaCD_add_one_of_isMulCommutative G
  omega

end Commutative

/-! ### 3. Cyclic Evaluations and Surjectivity onto $\mathbb{N}$ -/

section Cyclic

/-- A finite cyclic group of prime-power order $p^k$ ($p$ prime) satisfies
$\delta_{\mathcal{CD}}(G) = k$. -/
theorem deltaCD_isCyclic_prime_pow {G : Type*} [Group G] [Finite G] {p k : ℕ}
    (hp : p.Prime) (hcyc : IsCyclic G) (hcard : Nat.card G = p ^ k) :
    deltaCD G = k := by
  have hcomm : IsMulCommutative G := IsCyclic.isMulCommutative
  rw [deltaCD_eq_card_subgroups_sub_one_of_isMulCommutative G,
    TauCeti.card_subgroups_eq_card_divisors, hcard, Nat.divisors_prime_pow hp,
    Finset.card_map, Finset.card_range, Nat.add_sub_cancel]

/-- For every prime $p$ and exponent $k \in \mathbb{N}$,
$\delta_{\mathcal{CD}}(\mathrm{Multiplicative}(\mathbb{Z}/p^k\mathbb{Z})) = k$. -/
theorem deltaCD_multiplicative_zmod_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ)
    [Finite (Multiplicative (ZMod (p ^ k)))] :
    deltaCD (Multiplicative (ZMod (p ^ k))) = k := by
  have hne : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  have hcard : Nat.card (Multiplicative (ZMod (p ^ k))) = p ^ k := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  exact deltaCD_isCyclic_prime_pow hp inferInstance hcard

/-- The map $k \mapsto \delta_{\mathcal{CD}}(\mathrm{Multiplicative}(\mathbb{Z}/2^k\mathbb{Z}))$
surjects onto $\mathbb{N}$, witnessing that $\delta_{\mathcal{CD}}$ takes every natural-number
value on cyclic groups. -/
theorem surjective_deltaCD_cyclic_two_pow :
    Function.Surjective (fun k : ℕ ↦ deltaCD (Multiplicative (ZMod (2 ^ k)))) :=
  fun k ↦ ⟨k, deltaCD_multiplicative_zmod_prime_pow Nat.prime_two k⟩

/-- A cyclic group of order $p q$ for distinct primes $p \neq q$ satisfies
$\delta_{\mathcal{CD}}(G) = 3$. -/
theorem deltaCD_isCyclic_prime_mul_prime {G : Type*} [Group G] [Finite G] {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hcyc : IsCyclic G)
    (hcard : Nat.card G = p * q) :
    deltaCD G = 3 := by
  have hcomm : IsMulCommutative G := IsCyclic.isMulCommutative
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
  rw [deltaCD_eq_card_subgroups_sub_one_of_isMulCommutative G,
    TauCeti.card_subgroups_eq_card_divisors, hcard, hcop.card_divisors_mul,
    hp.divisors, hq.divisors, Finset.card_pair hp.ne_one.symm, Finset.card_pair hq.ne_one.symm]

end Cyclic

/-! ### 4. Small-Group Evaluations ($V_4$ and $S_3$) -/

section KleinFour

open scoped IsKleinFour

/-- Every Klein four-group $G$ satisfies $\delta_{\mathcal{CD}}(G) = 4$. -/
theorem deltaCD_isKleinFour {G : Type*} [Group G] [IsKleinFour G] :
    deltaCD G = 4 := by
  obtain ⟨e⟩ := IsKleinFour.nonempty_mulEquiv (G₁ := G) (G₂ := DihedralGroup 2)
  have hcomm : IsMulCommutative (DihedralGroup 2) := IsKleinFour.isMulCommutative
  rw [deltaCD_congr e, deltaCD_eq_card_subgroups_sub_one_of_isMulCommutative (DihedralGroup 2),
    DihedralGroup.card_subgroups_two]

end KleinFour

private def multiplicativeProdMulEquiv (α β : Type*) [Add α] [Add β] :
    Multiplicative (α × β) ≃* Multiplicative α × Multiplicative β where
  toFun x := (Multiplicative.ofAdd x.toAdd.1, Multiplicative.ofAdd x.toAdd.2)
  invFun p := Multiplicative.ofAdd (p.1.toAdd, p.2.toAdd)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- The Klein four-group $C_2 \times C_2$ satisfies $\delta_{\mathcal{CD}}(C_2 \times C_2) = 4$. -/
theorem deltaCD_zmod_two_prod_zmod_two :
    deltaCD (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) = 4 := by
  have hkf : IsKleinFour (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) :=
    (multiplicativeProdMulEquiv (ZMod 2) (ZMod 2)).isKleinFour
  exact deltaCD_isKleinFour

private noncomputable def dihedralThreeMulEquivPermFinThree :
    DihedralGroup 3 ≃* Equiv.Perm (Fin 3) :=
  let s : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let t : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have hs : s * s = 1 := by decide
  have ht : t * t = 1 := by decide
  have hs1 : s ≠ 1 := by decide
  have ht1 : t ≠ 1 := by decide
  have hn : orderOf (s * t) = 3 := orderOf_eq_prime (by decide) (by decide)
  have hgen : Subgroup.closure ({s, t} : Set (Equiv.Perm (Fin 3))) = ⊤ := by
    have hcases : ∀ σ : Equiv.Perm (Fin 3),
        σ = 1 ∨ σ = s ∨ σ = t ∨ σ = s * t ∨ σ = t * s ∨ σ = s * t * s := by decide
    refine eq_top_iff.mpr fun σ _ ↦ ?_
    have hs_mem : s ∈ Subgroup.closure ({s, t} : Set (Equiv.Perm (Fin 3))) :=
      Subgroup.subset_closure (by simp)
    have ht_mem : t ∈ Subgroup.closure ({s, t} : Set (Equiv.Perm (Fin 3))) :=
      Subgroup.subset_closure (by simp)
    rcases hcases σ with rfl | rfl | rfl | rfl | rfl | rfl
    · exact one_mem _
    · exact hs_mem
    · exact ht_mem
    · exact mul_mem hs_mem ht_mem
    · exact mul_mem ht_mem hs_mem
    · exact mul_mem (mul_mem hs_mem ht_mem) hs_mem
  TauCeti.dihedralGroupMulEquiv hs ht hs1 ht1 hn hgen

/-- The symmetric group $S_3$ (`Equiv.Perm (Fin 3)`) satisfies $\delta_{\mathcal{CD}}(S_3) = 5$. -/
theorem deltaCD_perm_fin_three : deltaCD (Equiv.Perm (Fin 3)) = 5 := by
  have hsub : Nat.card (Subgroup (Equiv.Perm (Fin 3))) = 6 := by
    rw [← Nat.card_congr dihedralThreeMulEquivPermFinThree.mapSubgroup.toEquiv,
      DihedralGroup.card_subgroups_three]
  have huniq : Unique (ChermakDelgado (Equiv.Perm (Fin 3))) :=
    { default := ⟨alternatingGroup (Fin 3),
        Subgroup.isChermakDelgado_alternatingGroup_fin_three⟩
      uniq := fun H ↦ ChermakDelgado.ext
        (Subgroup.isChermakDelgado_perm_fin_three_iff.mp H.isChermakDelgado) }
  have hadd := deltaCD_add_natCard_chermakDelgado (Equiv.Perm (Fin 3))
  rw [Nat.card_unique, hsub] at hadd
  omega

end Papers.arxiv_2211_14910
