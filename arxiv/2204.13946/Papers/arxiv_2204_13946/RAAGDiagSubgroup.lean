module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura Ciobanu, Albert Garreta, "Group
   equations with abelian predicates", arXiv:2204.13946 (v1), https://arxiv.org/abs/2204.13946.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_13946.RAAGWeakModules

/-!
# Diagonal Subgroups, Abelian-Primitive Elements, and `Γ₂` Counterexample

Formalizes the middle part of Section 6 of Ciobanu--Garreta (`arxiv:2204.13946`):
1. Centralizers of products of weak-module cliques (`\label{lem:C(gh)}`).
2. `diagGen` and PE-definability of `R_{diag, S}` (`\label{l: diag_PE_def}`).
3. The diagonal subgroup `diagSubgroup` (`G_{diag, S₁, S₂}`), `KDiag`, Lemma
   `\label{lem:ap_elements}` (PE-definability of `G_{diag, S₁, S₂}`, abelian-primitivity of
   `h₁, h₂`, and ambient PE-definability of `R_{h₁}, R_{h₂}, R_{h₁, h₂}` restricted to
   `G_{diag, S₁, S₂}` inside `(A(Γ), ab)`), together with the disproof witness
   `gamma2_diagSubgroup_commutator_witness` showing `G' ∩ G_d ≠ G_d'` on `Γ₂`.

## Main declarations

- `CiobanuGarreta.RAAGs.centralizer_clique_mul_clique_weakModules` (`\label{lem:C(gh)}`).
- `CiobanuGarreta.RAAGs.diagGen`, `CiobanuGarreta.RAAGs.isPEDefinableIn_relDiag_weakModule`
  (`\label{l: diag_PE_def}`).
- `CiobanuGarreta.RAAGs.diagSubgroup`, `CiobanuGarreta.RAAGs.KDiag`,
  `CiobanuGarreta.RAAGs.isPEDefinableIn_diagSubgroup`,
  `CiobanuGarreta.RAAGs.isAbelianPrimitive_diagGen_left`,
  `CiobanuGarreta.RAAGs.isAbelianPrimitive_diagGen_right`,
  `CiobanuGarreta.RAAGs.isPEDefinableIn_diagSubgroup_relElem_left`,
  `CiobanuGarreta.RAAGs.isPEDefinableIn_diagSubgroup_relElem_right`,
  `CiobanuGarreta.RAAGs.isPEDefinableIn_diagSubgroup_relPair` (`\label{lem:ap_elements}`).
- `CiobanuGarreta.RAAGs.gamma2Graph`, `CiobanuGarreta.RAAGs.gamma2_diagSubgroup_commutator_witness`.

## Source correspondence

- `main__1_.tex`:
  - `\label{lem:C(gh)}`: `centralizer_clique_mul_clique_weakModules`.
  - `\label{l: diag_PE_def}`: `isPEDefinableIn_relDiag_weakModule`.
  - `\label{lem:ap_elements}`: `diagSubgroup`, `isPEDefinableIn_diagSubgroup`,
    `isAbelianPrimitive_diagGen_left`, `isAbelianPrimitive_diagGen_right`,
    `isPEDefinableIn_diagSubgroup_relElem_left`, `isPEDefinableIn_diagSubgroup_relElem_right`,
    `isPEDefinableIn_diagSubgroup_relPair`.

## Formalization notes

In `\label{lem:ap_elements}`(3), the source asserts that `R_{h_1}, R_{h_2}, R_{h_1,h_2}` are
PE-definable in `(G_d, ab_{G_d})` via `G_d' ≤ G'`, implicitly identifying `G' ∩ G_d` with `G_d'`.
On the 4-vertex graph `Γ₂` (`gamma2Graph`), `[raagGen 0, raagGen 3] ∈ G' ∩ G_d` has trivial
abelianization in `G` yet nontrivial image in `Abelianization G_d`
(`gamma2_diagSubgroup_commutator_witness`), so `ab_G|_{G_d}` differs from `ab_{G_d}`.
We formulate Part (3) directly inside the ambient `(A(Γ), P, abelianPredSpec A(Γ))`.
-/

@[expose] public section

namespace Papers.arxiv_2204_13946.RAAGs

open SimpleGraph.RightAngledArtinGroup
open Papers.arxiv_2204_13946 Papers.arxiv_2204_13946.Technical
open scoped commutatorElement

/-! ### 1. Centralizer of Products of Weak-Module Cliques (`\label{lem:C(gh)}`) -/

section WeakModuleProductCentralizer

/-- **Centralizer of Weak-Module Products** (`\label{lem:C(gh)}`): if `S₁, S₂` are distinct
non-adjacent weak modules of `Γ` and `S₀ ⊆ S₁`, `T₀ ⊆ S₂` are nonempty finite subsets, then for
`g = ∏_{v ∈ S₀} v` and `h = ∏_{u ∈ T₀} u`, `C_{A(Γ)}(g * h) = ⟨g * h⟩ ⊔ A_Γ(Z(g * h))` and
`Z(g * h) ⊆ (S₁ ∪ S₂)ᶜ`, so `A_Γ(Z(g * h))` has zero exponent sums on `S₁ ∪ S₂`. -/
theorem centralizer_clique_mul_clique_weakModules {V : Type*} {Γ : SimpleGraph V}
    {S₁ S₂ : Set V} (hS₁ : IsWeakModule Γ S₁) (hS₂ : IsWeakModule Γ S₂) (hne : S₁ ≠ S₂)
    (hno : ∀ u ∈ S₁, ∀ v ∈ S₂, ¬ Γ.Adj u v) {S₀ T₀ : Finset V}
    (hS₀_ne : S₀.Nonempty) (hT₀_ne : T₀.Nonempty)
    (hS₀_sub : (S₀ : Set V) ⊆ S₁) (hT₀_sub : (T₀ : Set V) ⊆ S₂) :
    let g : Γ.RightAngledArtinGroup :=
      S₀.noncommProd Γ.raagGen
        (fun _ hu _ hv hne' ↦ Γ.commute_raagGen_of_adj
          (hS₁.isClique (hS₀_sub hu) (hS₀_sub hv) hne'))
    let h : Γ.RightAngledArtinGroup :=
      T₀.noncommProd Γ.raagGen
        (fun _ hu _ hv hne' ↦ Γ.commute_raagGen_of_adj
          (hS₂.isClique (hT₀_sub hu) (hT₀_sub hv) hne'))
    IsCyclicallyReduced Γ (g * h) ∧
    IsRootElement Γ (g * h) ∧
    (support (g * h) : Set V) = (S₀ : Set V) ∪ (T₀ : Set V) ∧
    ((Γᶜ).induce (support (g * h) : Set V)).Connected ∧
    Subgroup.centralizer {g * h} =
      Subgroup.zpowers (g * h) ⊔ parabolicSubgroup Γ (centralizerVerts Γ (g * h)) ∧
    Nonempty (Subgroup.centralizer {g * h} ≃*
      Multiplicative ℤ × (Γ.induce (centralizerVerts Γ (g * h))).RightAngledArtinGroup) ∧
    centralizerVerts Γ (g * h) ⊆ (S₁ ∪ S₂)ᶜ ∧
    ∀ x ∈ parabolicSubgroup Γ (centralizerVerts Γ (g * h)),
      ∀ v ∈ S₁ ∪ S₂, expSumHom Γ v x = 1 := by
  intro g h
  have hdisj_set : Disjoint S₁ S₂ := hS₁.disjoint_of_ne hS₂ hne
  have hdisj : Disjoint S₀ T₀ := Finset.disjoint_left.mpr fun v hvS hvT ↦
    Set.disjoint_left.mp hdisj_set (hS₀_sub hvS) (hT₀_sub hvT)
  have hS₀_cl : Γ.IsClique (S₀ : Set V) := fun _ hu _ hv hne' ↦
    hS₁.isClique (hS₀_sub hu) (hS₀_sub hv) hne'
  have hT₀_cl : Γ.IsClique (T₀ : Set V) := fun _ hu _ hv hne' ↦
    hS₂.isClique (hT₀_sub hu) (hT₀_sub hv) hne'
  have hno' : ∀ u ∈ S₀, ∀ v ∈ T₀, ¬ Γ.Adj u v := fun u hu v hv ↦
    hno u (hS₀_sub hu) v (hT₀_sub hv)
  obtain ⟨hc_cyc, hc_root, hc_supp, hc_conn, hc_cent, hc_iso⟩ :=
    centralizer_clique_mul_clique hS₀_ne hT₀_ne hdisj hS₀_cl hT₀_cl hno'
  have hZ_sub : centralizerVerts Γ (g * h) ⊆ (S₁ ∪ S₂)ᶜ := by
    intro w hw hw_union
    rcases hw_union with hw₁ | hw₂
    · obtain ⟨v, hv⟩ := hT₀_ne
      have hv_supp : v ∈ support (g * h) := by
        change v ∈ (support (g * h) : Set V)
        rw [hc_supp]
        exact Or.inr hv
      exact hno w hw₁ v (hT₀_sub hv) (mem_centralizerVerts_iff.mp hw v hv_supp).symm
    · obtain ⟨u, hu⟩ := hS₀_ne
      have hu_supp : u ∈ support (g * h) := by
        change u ∈ (support (g * h) : Set V)
        rw [hc_supp]
        exact Or.inl hu
      exact hno u (hS₀_sub hu) w hw₂ (mem_centralizerVerts_iff.mp hw u hu_supp)
  refine ⟨hc_cyc, hc_root, hc_supp, hc_conn, hc_cent, hc_iso, hZ_sub, fun x hx v hv ↦ ?_⟩
  apply expSumHom_eq_one_of_notMem_support
  intro hvs
  exact hZ_sub (mem_parabolicSubgroup_iff_support_subset.mp hx hvs) hv

end WeakModuleProductCentralizer

/-! ### 2. `diagGen` and PE-Definability of `R_{diag, S}` (`\label{l: diag_PE_def}`) -/

section RelDiagWeakModule

private lemma sup_commute_mem_iff {G : Type*} [Group G] (A B : Subgroup G)
    (hcomm : ∀ a ∈ A, ∀ b ∈ B, Commute a b) {x : G} :
    x ∈ A ⊔ B ↔ ∃ a ∈ A, ∃ b ∈ B, x = a * b := by
  let S : Subgroup G :=
    { carrier := {x | ∃ a ∈ A, ∃ b ∈ B, x = a * b}
      one_mem' := ⟨1, A.one_mem, 1, B.one_mem, (mul_one 1).symm⟩
      mul_mem' := by
        rintro _ _ ⟨a₁, ha₁, b₁, hb₁, rfl⟩ ⟨a₂, ha₂, b₂, hb₂, rfl⟩
        refine ⟨a₁ * a₂, A.mul_mem ha₁ ha₂, b₁ * b₂, B.mul_mem hb₁ hb₂, ?_⟩
        calc (a₁ * b₁) * (a₂ * b₂)
            = a₁ * (b₁ * a₂) * b₂ := by simp only [mul_assoc]
          _ = a₁ * (a₂ * b₁) * b₂ := by rw [(hcomm a₂ ha₂ b₁ hb₁).symm.eq]
          _ = (a₁ * a₂) * (b₁ * b₂) := by simp only [mul_assoc]
      inv_mem' := by
        rintro _ ⟨a, ha, b, hb, rfl⟩
        refine ⟨a⁻¹, A.inv_mem ha, b⁻¹, B.inv_mem hb, ?_⟩
        rw [mul_inv_rev, (hcomm a ha b hb).inv_inv.eq] }
  have hle : A ⊔ B ≤ S := sup_le (fun a ha ↦ ⟨a, ha, 1, B.one_mem, (mul_one a).symm⟩)
    (fun b hb ↦ ⟨1, A.one_mem, b, hb, (one_mul b).symm⟩)
  constructor
  · intro hx
    exact hle hx
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left ha) (Subgroup.mem_sup_right hb)

/-- Product-of-elements characterization of `⟨g⟩ ⊔ A_Γ(Z(g))`. -/
theorem zpowers_sup_centralizer_parabolic_mem_iff {V : Type*} {Γ : SimpleGraph V}
    {g x : Γ.RightAngledArtinGroup} :
    x ∈ Subgroup.zpowers g ⊔ parabolicSubgroup Γ (centralizerVerts Γ g) ↔
      ∃ t : ℤ, ∃ p ∈ parabolicSubgroup Γ (centralizerVerts Γ g), x = g ^ t * p := by
  rw [sup_commute_mem_iff]
  · simp only [Subgroup.mem_zpowers_iff]
    exact ⟨fun ⟨_, ⟨t, rfl⟩, p, hp, hx⟩ ↦ ⟨t, p, hp, hx⟩,
      fun ⟨t, p, hp, hx⟩ ↦ ⟨g ^ t, ⟨t, rfl⟩, p, hp, hx⟩⟩
  · intro a ha b hb
    obtain ⟨t, rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
    have hgb : Commute g b := commute_of_support_adj fun u hu v hv ↦
      mem_centralizerVerts_iff.mp (mem_parabolicSubgroup_iff_support_subset.mp hb hv) u hu
    exact hgb.zpow_left t

private lemma finset_noncommProd_eq_toList_prod {α β : Type*} [Monoid β]
    (s : Finset α) (f : α → β) (comm : (s : Set α).Pairwise (Function.onFun Commute f)) :
    s.noncommProd f comm = (s.toList.map f).prod := by
  have haux : ∀ (m : Multiset α) (hm : m = (s.toList : Multiset α))
      (hc : {x | x ∈ m.map f}.Pairwise Commute),
      (m.map f).noncommProd hc = (s.toList.map f).prod := by
    intro m hm hc
    subst hm
    exact Multiset.noncommProd_coe _ _
  exact haux s.1 s.coe_toList.symm _

/-- Product `∏_{v ∈ S} v` of standard generators over a finite clique `S`. -/
noncomputable def diagGen {V : Type*} [Finite V] (Γ : SimpleGraph V) (S : Set V)
    (hS : Γ.IsClique S) : Γ.RightAngledArtinGroup :=
  let FS : Finset V := (Set.toFinite S).toFinset
  FS.noncommProd Γ.raagGen fun _ hu _ hv hne ↦
    Γ.commute_raagGen_of_adj (hS ((Set.Finite.mem_toFinset _).mp hu)
      ((Set.Finite.mem_toFinset _).mp hv) hne)

/-- Definitional unfolding of `diagGen`. -/
theorem diagGen_def {V : Type*} [Finite V] (Γ : SimpleGraph V) (S : Set V)
    (hS : Γ.IsClique S) :
    diagGen Γ S hS = (Set.toFinite S).toFinset.noncommProd Γ.raagGen (fun _ hu _ hv hne ↦
      Γ.commute_raagGen_of_adj (hS ((Set.Finite.mem_toFinset _).mp hu)
        ((Set.Finite.mem_toFinset _).mp hv) hne)) := rfl

/-- Evaluating `expSumHom Γ v` on `diagGen Γ S hS`. -/
@[simp, grind =] theorem expSumHom_diagGen {V : Type*} [Finite V] (Γ : SimpleGraph V)
    (S : Set V) (hS : Γ.IsClique S) (v : V) :
    expSumHom Γ v (diagGen Γ S hS) =
      by classical exact if v ∈ S then Multiplicative.ofAdd 1 else 1 := by
  classical
  dsimp only [diagGen]
  let FS : Finset V := (Set.toFinite S).toFinset
  have hprod := finset_noncommProd_eq_toList_prod FS Γ.raagGen (fun _ hu _ hv hne ↦
    Γ.commute_raagGen_of_adj (hS ((Set.Finite.mem_toFinset _).mp hu)
      ((Set.Finite.mem_toFinset _).mp hv) hne))
  rw [hprod, map_list_prod, List.map_map,
    Finset.prod_map_toList (f := ⇑(expSumHom Γ v) ∘ Γ.raagGen)]
  by_cases hv : v ∈ S
  · have hvFS : v ∈ FS := (Set.Finite.mem_toFinset _).mpr hv
    rw [Finset.prod_eq_single v
      (fun w _ hne ↦ by simp [hne])
      (fun hv' ↦ absurd hvFS hv')]
    simp [hv]
  · have hnv : v ∉ FS := fun h ↦ hv ((Set.Finite.mem_toFinset _).mp h)
    simp [hnv, hv]

/-- `diagGen Γ S hS` lies in `parabolicSubgroup Γ S`. -/
theorem diagGen_mem_parabolicSubgroup {V : Type*} [Finite V] (Γ : SimpleGraph V)
    (S : Set V) (hS : Γ.IsClique S) :
    diagGen Γ S hS ∈ parabolicSubgroup Γ S := by
  dsimp only [diagGen]
  let FS : Finset V := (Set.toFinite S).toFinset
  have hprod := finset_noncommProd_eq_toList_prod FS Γ.raagGen (fun _ hu _ hv hne ↦
    Γ.commute_raagGen_of_adj (hS ((Set.Finite.mem_toFinset _).mp hu)
      ((Set.Finite.mem_toFinset _).mp hv) hne))
  rw [hprod]
  refine Subgroup.list_prod_mem _ fun x hx ↦ ?_
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
  rw [raagGen_mem_parabolicSubgroup_iff]
  exact (Set.Finite.mem_toFinset _).mp (Finset.mem_toList.mp hw)

/-- **PE-Definability of `R_{diag, S}`** (`\label{l: diag_PE_def}`): if `S` and `T` are distinct
non-adjacent weak modules of a finite graph `Γ`, then `relDiag (expSumHom Γ) S` is
PE-definable in `(A(Γ), ab)`. -/
theorem isPEDefinableIn_relDiag_weakModule {V ι : Type*} [Finite V] [Primcodable ι]
    {Γ : SimpleGraph V} (P : Group.Generators Γ.RightAngledArtinGroup ι)
    {S T : Set V} (hS : IsWeakModule Γ S) (hT : IsWeakModule Γ T) (hne : S ≠ T)
    (hno : ∀ u ∈ S, ∀ v ∈ T, ¬ Γ.Adj u v) :
    Set.IsPEDefinableIn P (abelianPredSpec Γ.RightAngledArtinGroup) 1
      (relDiag (expSumHom Γ) S) := by
  classical
  obtain ⟨v₀, hv₀⟩ := hS.1
  obtain ⟨u₀, hu₀⟩ := hT.1
  let FS : Finset V := (Set.toFinite S).toFinset
  have hFS_ne : FS.Nonempty := ⟨v₀, (Set.Finite.mem_toFinset _).mpr hv₀⟩
  have hFS_sub : (FS : Set V) ⊆ S := fun w hw ↦ (Set.Finite.mem_toFinset _).mp hw
  have hT₀_sub : (({u₀} : Finset V) : Set V) ⊆ T := by simpa using hu₀
  have hres := centralizer_clique_mul_clique_weakModules hS hT hne hno
    hFS_ne (Finset.singleton_nonempty u₀) hFS_sub hT₀_sub
  let w : Γ.RightAngledArtinGroup := diagGen Γ S hS.isClique
  let wu : Γ.RightAngledArtinGroup := w * Γ.raagGen u₀
  have hwu_eq : wu = FS.noncommProd Γ.raagGen
      (fun _ hu _ hv hne' ↦ Γ.commute_raagGen_of_adj
        (hS.isClique (hFS_sub hu) (hFS_sub hv) hne')) *
      ({u₀} : Finset V).noncommProd Γ.raagGen
      (fun _ hu _ hv hne' ↦ Γ.commute_raagGen_of_adj
        (hT.isClique (hT₀_sub hu) (hT₀_sub hv) hne')) := by
    simp [wu, w, diagGen, FS]
  rcases hres with ⟨_, _, hc_supp, _, hc_cent, _, hc_sub, hc_exp⟩
  rw [← hwu_eq] at hc_supp hc_cent hc_sub hc_exp
  have hwu_exp : ∀ s ∈ S, expSumHom Γ s wu = Multiplicative.ofAdd 1 := fun s hs ↦ by
    have hsu : u₀ ≠ s := fun h ↦ Set.disjoint_left.mp (hS.disjoint_of_ne hT hne) hs (h ▸ hu₀)
    simp [wu, w, hs, hsu]
  let R := abelianPredSpec Γ.RightAngledArtinGroup
  let G := Γ.RightAngledArtinGroup
  let Φ_cent := (Set.isPEDefinableIn_centralizer P R wu).choose
  have hΦ_cent : ∀ a : Fin 1 → G, a ∈ {a : Fin 1 → G | a 0 * wu = wu * a 0} ↔
      ∃ σ : ℕ → G, (∀ i : Fin 1, σ i.1 = a i) ∧ Φ_cent.Satisfies P R σ :=
    fun a ↦ (Set.isPEDefinableIn_centralizer P R wu).choose_spec a
  let Φ_R := (isPEDefinableIn_relSet_weakModule P hS).choose
  have hΦ_R : ∀ a : Fin 2 → G, a ∈ relSet (expSumHom Γ) S ↔
      ∃ σ : ℕ → G, (∀ i : Fin 2, σ i.1 = a i) ∧ Φ_R.Satisfies P R σ :=
    fun a ↦ (isPEDefinableIn_relSet_weakModule P hS).choose_spec a
  let conj : List (List ℕ × GroupEqFormula ι) := [([1], Φ_cent), ([0, 1], Φ_R)]
  refine isPEDefinableIn_exists_conjuncts P R 1 2 (by omega) conj ?_ fun a ↦ ?_
  · intro p hp u hu
    simp only [conj, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu <;> omega
  · simp only [mem_relDiag_iff, conj, conjSat_cons, conjSat_nil, and_true,
      conjSat_singleton_pred P R hΦ_cent [1] rfl,
      conjSat_singleton_pred P R hΦ_R [0, 1] rfl]
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, List.getElem_cons_zero,
      List.getElem_cons_succ, mem_relSet_iff]
    constructor
    · intro ha
      let t : ℤ := Multiplicative.toAdd (expSumHom Γ v₀ (a 0))
      refine ⟨fun k ↦ if k = 0 then a 0 else wu ^ t, fun i ↦ by fin_cases i; rfl,
        (Commute.refl wu).zpow_left t |>.eq, ?_⟩
      · intro s hs
        change expSumHom Γ s (a 0) = expSumHom Γ s (wu ^ t)
        rw [ha s hs v₀ hv₀]
        simp [hwu_exp s hs, t, ← ofAdd_zsmul]
    · rintro ⟨σ, hσ, hcent, hrel⟩ s hs s' hs'
      have hcent' : σ 1 * wu = wu * σ 1 := hcent
      have hz_cent : σ 1 ∈ Subgroup.centralizer {wu} :=
        Subgroup.mem_centralizer_singleton_iff.mpr hcent'
      rw [hc_cent, zpowers_sup_centralizer_parabolic_mem_iff] at hz_cent
      obtain ⟨t, p, hp, hσ_eq⟩ := hz_cent
      have hs_val : expSumHom Γ s (σ 1) = Multiplicative.ofAdd t := by
        rw [hσ_eq, map_mul, map_zpow, hwu_exp s hs, hc_exp p hp s (Or.inl hs), mul_one,
          ← ofAdd_zsmul]
        simp
      have hs'_val : expSumHom Γ s' (σ 1) = Multiplicative.ofAdd t := by
        rw [hσ_eq, map_mul, map_zpow, hwu_exp s' hs', hc_exp p hp s' (Or.inl hs'), mul_one,
          ← ofAdd_zsmul]
        simp
      rw [← hσ 0]
      exact (hrel s hs).trans ((hs_val.trans hs'_val.symm).trans (hrel s' hs').symm)

end RelDiagWeakModule

/-! ### 3. Diagonal Subgroup `G_{diag, S₁, S₂}` and Lemma `\label{lem:ap_elements}` -/

section DiagSubgroup

/-- The diagonal subgroup `G_{diag, S₁, S₂}` of `A(Γ)` consisting of elements whose exponent sums
are constant on `S₁` and constant on `S₂`. -/
def diagSubgroup {V : Type*} (Γ : SimpleGraph V) (S₁ S₂ : Set V) :
    Subgroup Γ.RightAngledArtinGroup where
  carrier := {g | (∀ u ∈ S₁, ∀ v ∈ S₁, expSumHom Γ u g = expSumHom Γ v g) ∧
    (∀ u ∈ S₂, ∀ v ∈ S₂, expSumHom Γ u g = expSumHom Γ v g)}
  one_mem' := ⟨fun _ _ _ _ ↦ by simp, fun _ _ _ _ ↦ by simp⟩
  mul_mem' := fun ha hb ↦
    ⟨fun u hu v hv ↦ by simp [ha.1 u hu v hv, hb.1 u hu v hv],
     fun u hu v hv ↦ by simp [ha.2 u hu v hv, hb.2 u hu v hv]⟩
  inv_mem' := fun ha ↦
    ⟨fun u hu v hv ↦ by simp [ha.1 u hu v hv],
     fun u hu v hv ↦ by simp [ha.2 u hu v hv]⟩

/-- Definitional membership characterization for `diagSubgroup`. -/
@[simp, grind =] theorem mem_diagSubgroup_iff {V : Type*} (Γ : SimpleGraph V) (S₁ S₂ : Set V)
    (g : Γ.RightAngledArtinGroup) :
    g ∈ diagSubgroup Γ S₁ S₂ ↔
      (∀ u ∈ S₁, ∀ v ∈ S₁, expSumHom Γ u g = expSumHom Γ v g) ∧
      (∀ u ∈ S₂, ∀ v ∈ S₂, expSumHom Γ u g = expSumHom Γ v g) := Iff.rfl

/-- `diagSubgroup Γ S₁ S₂` is a normal subgroup of `Γ.RightAngledArtinGroup`. -/
theorem diagSubgroup_normal {V : Type*} (Γ : SimpleGraph V) (S₁ S₂ : Set V) :
    (diagSubgroup Γ S₁ S₂).Normal :=
  ⟨fun n hn x ↦ by
    simp only [mem_diagSubgroup_iff] at hn ⊢
    exact ⟨fun u hu v hv ↦ by simpa [map_mul, map_inv] using hn.1 u hu v hv,
      fun u hu v hv ↦ by simpa [map_mul, map_inv] using hn.2 u hu v hv⟩⟩

/-- Normal subgroup `KDiag Γ S₁ S₂ = {g ∈ A(Γ) | ∀ s ∈ S₁ ∪ S₂, expSumHom Γ s g = 1}`. -/
def KDiag {V : Type*} (Γ : SimpleGraph V) (S₁ S₂ : Set V) :
    Subgroup Γ.RightAngledArtinGroup where
  carrier := {g | ∀ s ∈ S₁ ∪ S₂, expSumHom Γ s g = 1}
  one_mem' := fun _ _ ↦ map_one _
  mul_mem' := fun ha hb s hs ↦ by simp [ha s hs, hb s hs]
  inv_mem' := fun ha s hs ↦ by simp [ha s hs]

/-- Definitional membership characterization for `KDiag`. -/
@[simp, grind =] theorem mem_kDiag_iff {V : Type*} (Γ : SimpleGraph V) (S₁ S₂ : Set V)
    (g : Γ.RightAngledArtinGroup) :
    g ∈ KDiag Γ S₁ S₂ ↔ ∀ s ∈ S₁ ∪ S₂, expSumHom Γ s g = 1 := Iff.rfl

/-- `KDiag Γ S₁ S₂` is normal in `Γ.RightAngledArtinGroup`. -/
theorem kDiag_normal {V : Type*} (Γ : SimpleGraph V) (S₁ S₂ : Set V) :
    (KDiag Γ S₁ S₂).Normal :=
  ⟨fun n hn x ↦ by
    rw [mem_kDiag_iff] at hn ⊢
    intro s hs
    simp [hn s hs]⟩

/-- `KDiag Γ S₁ S₂ ≤ diagSubgroup Γ S₁ S₂`. -/
theorem kDiag_le_diagSubgroup {V : Type*} (Γ : SimpleGraph V) (S₁ S₂ : Set V) :
    KDiag Γ S₁ S₂ ≤ diagSubgroup Γ S₁ S₂ := by
  intro g hg
  rw [mem_kDiag_iff] at hg
  rw [mem_diagSubgroup_iff]
  exact ⟨fun u hu v hv ↦ (hg u (Or.inl hu)).trans (hg v (Or.inl hv)).symm,
    fun u hu v hv ↦ (hg u (Or.inr hu)).trans (hg v (Or.inr hv)).symm⟩

/-- `commutator A(Γ) ≤ KDiag Γ S₁ S₂`. -/
theorem commutator_le_kDiag {V : Type*} (Γ : SimpleGraph V) (S₁ S₂ : Set V) :
    commutator Γ.RightAngledArtinGroup ≤ KDiag Γ S₁ S₂ := by
  rw [commutator_eq_closure, Subgroup.closure_le]
  rintro x ⟨a, b, rfl⟩
  rw [SetLike.mem_coe, mem_kDiag_iff]
  intro s _
  apply Multiplicative.toAdd.injective
  simp [commutatorElement_def]

/-- `commutator A(Γ) ≤ diagSubgroup Γ S₁ S₂`. -/
theorem commutator_le_diagSubgroup {V : Type*} (Γ : SimpleGraph V) (S₁ S₂ : Set V) :
    commutator Γ.RightAngledArtinGroup ≤ diagSubgroup Γ S₁ S₂ :=
  (commutator_le_kDiag Γ S₁ S₂).trans (kDiag_le_diagSubgroup Γ S₁ S₂)

/-- `diagGen Γ S₁ hS₁ ∈ diagSubgroup Γ S₁ S₂` when `S₁` and `S₂` are disjoint. -/
theorem diagGen_mem_diagSubgroup_left {V : Type*} [Finite V] {Γ : SimpleGraph V}
    {S₁ S₂ : Set V} (hS₁ : Γ.IsClique S₁) (hdisj : Disjoint S₁ S₂) :
    diagGen Γ S₁ hS₁ ∈ diagSubgroup Γ S₁ S₂ := by
  rw [mem_diagSubgroup_iff]
  refine ⟨fun u hu v hv ↦ by simp [hu, hv], fun u hu v hv ↦ ?_⟩
  have hu1 : u ∉ S₁ := Set.disjoint_right.mp hdisj hu
  have hv1 : v ∉ S₁ := Set.disjoint_right.mp hdisj hv
  simp [hu1, hv1]

/-- `diagGen Γ S₂ hS₂ ∈ diagSubgroup Γ S₁ S₂` when `S₁` and `S₂` are disjoint. -/
theorem diagGen_mem_diagSubgroup_right {V : Type*} [Finite V] {Γ : SimpleGraph V}
    {S₁ S₂ : Set V} (hS₂ : Γ.IsClique S₂) (hdisj : Disjoint S₁ S₂) :
    diagGen Γ S₂ hS₂ ∈ diagSubgroup Γ S₁ S₂ := by
  rw [mem_diagSubgroup_iff]
  refine ⟨fun u hu v hv ↦ ?_, fun u hu v hv ↦ by simp [hu, hv]⟩
  have hu2 : u ∉ S₂ := Set.disjoint_left.mp hdisj hu
  have hv2 : v ∉ S₂ := Set.disjoint_left.mp hdisj hv
  simp [hu2, hv2]

/-- **Lemma `lem:ap_elements`, Part (1)**: `diagSubgroup Γ S₁ S₂` is PE-definable in
`(A(Γ), ab)`. -/
theorem isPEDefinableIn_diagSubgroup {V ι : Type*} [Finite V] [Primcodable ι]
    {Γ : SimpleGraph V} (P : Group.Generators Γ.RightAngledArtinGroup ι)
    {S₁ S₂ : Set V} (hS₁ : IsWeakModule Γ S₁) (hS₂ : IsWeakModule Γ S₂) (hne : S₁ ≠ S₂)
    (hno : ∀ u ∈ S₁, ∀ v ∈ S₂, ¬ Γ.Adj u v) :
    Set.IsPEDefinableIn P (abelianPredSpec Γ.RightAngledArtinGroup) 1
      {a : Fin 1 → Γ.RightAngledArtinGroup | a 0 ∈ diagSubgroup Γ S₁ S₂} := by
  have h1 := isPEDefinableIn_relDiag_weakModule P hS₁ hS₂ hne hno
  have h2 := isPEDefinableIn_relDiag_weakModule P hS₂ hS₁ hne.symm
    (fun u hu v hv hadj ↦ hno v hv u hu hadj.symm)
  exact Set.IsPEDefinableIn.congr
    (Set.ext fun a ↦ by simp [mem_relDiag_iff, mem_diagSubgroup_iff]) (h1.inter h2)

/-- **Lemma `lem:ap_elements`, Part (2)**: `diagGen Γ S₁ hS₁.isClique` is abelian-primitive in
`diagSubgroup Γ S₁ S₂`. -/
theorem isAbelianPrimitive_diagGen_left {V : Type*} [Finite V] {Γ : SimpleGraph V}
    {S₁ S₂ : Set V} (hS₁ : IsWeakModule Γ S₁) (hS₂ : IsWeakModule Γ S₂) (hne : S₁ ≠ S₂)
    {v₁ : V} (hv₁ : v₁ ∈ S₁) :
    IsAbelianPrimitive (⟨diagGen Γ S₁ hS₁.isClique,
      diagGen_mem_diagSubgroup_left hS₁.isClique (hS₁.disjoint_of_ne hS₂ hne)⟩ :
        diagSubgroup Γ S₁ S₂) := by
  rw [isAbelianPrimitive_iff_exists_hom_int]
  refine ⟨(expSumHom Γ v₁).comp (diagSubgroup Γ S₁ S₂).subtype, ?_⟩
  simp [hv₁]

/-- **Lemma `lem:ap_elements`, Part (2)** (second element): `diagGen Γ S₂ hS₂.isClique` is
abelian-primitive in `diagSubgroup Γ S₁ S₂`. -/
theorem isAbelianPrimitive_diagGen_right {V : Type*} [Finite V] {Γ : SimpleGraph V}
    {S₁ S₂ : Set V} (hS₁ : IsWeakModule Γ S₁) (hS₂ : IsWeakModule Γ S₂) (hne : S₁ ≠ S₂)
    {v₂ : V} (hv₂ : v₂ ∈ S₂) :
    IsAbelianPrimitive (⟨diagGen Γ S₂ hS₂.isClique,
      diagGen_mem_diagSubgroup_right hS₂.isClique (hS₁.disjoint_of_ne hS₂ hne)⟩ :
        diagSubgroup Γ S₁ S₂) := by
  rw [isAbelianPrimitive_iff_exists_hom_int]
  refine ⟨(expSumHom Γ v₂).comp (diagSubgroup Γ S₁ S₂).subtype, ?_⟩
  simp [hv₂]

/-- **Lemma `lem:ap_elements`, Part (3)** (ambient PE-definability of `R_{h₁}` restricted to
`diagSubgroup Γ S₁ S₂` inside `(A(Γ), ab)`). -/
theorem isPEDefinableIn_diagSubgroup_relElem_left {V ι : Type*} [Finite V] [Primcodable ι]
    {Γ : SimpleGraph V} (P : Group.Generators Γ.RightAngledArtinGroup ι)
    {S₁ S₂ : Set V} (hS₁ : IsWeakModule Γ S₁) (hS₂ : IsWeakModule Γ S₂) (hne : S₁ ≠ S₂)
    (hno : ∀ u ∈ S₁, ∀ v ∈ S₂, ¬ Γ.Adj u v) {v₁ : V} (hv₁ : v₁ ∈ S₁) :
    Set.IsPEDefinableIn P (abelianPredSpec Γ.RightAngledArtinGroup) 2
      {a : Fin 2 → Γ.RightAngledArtinGroup |
        a 0 ∈ diagSubgroup Γ S₁ S₂ ∧ a 1 ∈ diagSubgroup Γ S₁ S₂ ∧
          expSumHom Γ v₁ (a 0) = expSumHom Γ v₁ (a 1)} := by
  let R := abelianPredSpec Γ.RightAngledArtinGroup
  let G := Γ.RightAngledArtinGroup
  let Φ_H := (isPEDefinableIn_diagSubgroup P hS₁ hS₂ hne hno).choose
  have hΦ_H : ∀ a : Fin 1 → G, a ∈ {a : Fin 1 → G | a 0 ∈ diagSubgroup Γ S₁ S₂} ↔
      ∃ σ : ℕ → G, (∀ i : Fin 1, σ i.1 = a i) ∧ Φ_H.Satisfies P R σ :=
    fun a ↦ (isPEDefinableIn_diagSubgroup P hS₁ hS₂ hne hno).choose_spec a
  let Φ_R := (isPEDefinableIn_relSet_weakModule P hS₁).choose
  have hΦ_R : ∀ a : Fin 2 → G, a ∈ relSet (expSumHom Γ) S₁ ↔
      ∃ σ : ℕ → G, (∀ i : Fin 2, σ i.1 = a i) ∧ Φ_R.Satisfies P R σ :=
    fun a ↦ (isPEDefinableIn_relSet_weakModule P hS₁).choose_spec a
  let conj : List (List ℕ × GroupEqFormula ι) := [([0], Φ_H), ([1], Φ_H), ([0, 1], Φ_R)]
  refine isPEDefinableIn_exists_conjuncts P R 2 2 (by omega) conj ?_ fun a ↦ ?_
  · intro p hp u hu
    simp only [conj, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu <;> omega
  · simp only [Set.mem_ofPred_eq, conj, conjSat_cons, conjSat_nil, and_true,
      conjSat_singleton_pred P R hΦ_H [0] rfl,
      conjSat_singleton_pred P R hΦ_H [1] rfl,
      conjSat_singleton_pred P R hΦ_R [0, 1] rfl]
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, List.getElem_cons_zero,
      List.getElem_cons_succ, mem_relSet_iff]
    constructor
    · rintro ⟨ha0, ha1, heq⟩
      have ha0' := (mem_diagSubgroup_iff Γ S₁ S₂ (a 0)).mp ha0
      have ha1' := (mem_diagSubgroup_iff Γ S₁ S₂ (a 1)).mp ha1
      refine ⟨fun i ↦ a ⟨min i 1, by omega⟩, fun i ↦ by fin_cases i <;> rfl, ha0, ha1,
        fun s hs ↦ ?_⟩
      change expSumHom Γ s (a 0) = expSumHom Γ s (a 1)
      rw [ha0'.1 s hs v₁ hv₁, ha1'.1 s hs v₁ hv₁, heq]
    · rintro ⟨σ, hσ, h0, h1, hrel⟩
      change σ 0 ∈ diagSubgroup Γ S₁ S₂ at h0
      change σ 1 ∈ diagSubgroup Γ S₁ S₂ at h1
      have hs0 : σ 0 = a 0 := hσ 0
      have hs1 : σ 1 = a 1 := hσ 1
      rw [hs0] at h0
      rw [hs1] at h1
      refine ⟨h0, h1, ?_⟩
      rw [← hs0, ← hs1]
      exact hrel v₁ hv₁

/-- **Lemma `lem:ap_elements`, Part (3)** (ambient PE-definability of `R_{h₂}` restricted to
`diagSubgroup Γ S₁ S₂` inside `(A(Γ), ab)`). -/
theorem isPEDefinableIn_diagSubgroup_relElem_right {V ι : Type*} [Finite V] [Primcodable ι]
    {Γ : SimpleGraph V} (P : Group.Generators Γ.RightAngledArtinGroup ι)
    {S₁ S₂ : Set V} (hS₁ : IsWeakModule Γ S₁) (hS₂ : IsWeakModule Γ S₂) (hne : S₁ ≠ S₂)
    (hno : ∀ u ∈ S₁, ∀ v ∈ S₂, ¬ Γ.Adj u v) {v₂ : V} (hv₂ : v₂ ∈ S₂) :
    Set.IsPEDefinableIn P (abelianPredSpec Γ.RightAngledArtinGroup) 2
      {a : Fin 2 → Γ.RightAngledArtinGroup |
        a 0 ∈ diagSubgroup Γ S₁ S₂ ∧ a 1 ∈ diagSubgroup Γ S₁ S₂ ∧
          expSumHom Γ v₂ (a 0) = expSumHom Γ v₂ (a 1)} := by
  have h := isPEDefinableIn_diagSubgroup_relElem_left P hS₂ hS₁ hne.symm
    (fun u hu v hv hadj ↦ hno v hv u hu hadj.symm) hv₂
  refine Set.IsPEDefinableIn.congr (Set.ext fun a ↦ ?_) h
  simp only [Set.mem_ofPred_eq, mem_diagSubgroup_iff]
  tauto

/-- **Lemma `lem:ap_elements`, Part (3)** (ambient PE-definability of `R_{h₁, h₂}` restricted to
`diagSubgroup Γ S₁ S₂` inside `(A(Γ), ab)`). -/
theorem isPEDefinableIn_diagSubgroup_relPair {V ι : Type*} [Finite V] [Primcodable ι]
    {Γ : SimpleGraph V} (P : Group.Generators Γ.RightAngledArtinGroup ι)
    {S₁ S₂ : Set V} (hS₁ : IsWeakModule Γ S₁) (hS₂ : IsWeakModule Γ S₂) (hne : S₁ ≠ S₂)
    (hno : ∀ u ∈ S₁, ∀ v ∈ S₂, ¬ Γ.Adj u v) {v₁ v₂ : V} (hv₁ : v₁ ∈ S₁) (hv₂ : v₂ ∈ S₂) :
    Set.IsPEDefinableIn P (abelianPredSpec Γ.RightAngledArtinGroup) 2
      {a : Fin 2 → Γ.RightAngledArtinGroup |
        a 0 ∈ diagSubgroup Γ S₁ S₂ ∧ a 1 ∈ diagSubgroup Γ S₁ S₂ ∧
          expSumHom Γ v₁ (a 0) = expSumHom Γ v₂ (a 1)} := by
  classical
  let FS₁ : Finset V := (Set.toFinite S₁).toFinset
  let FS₂ : Finset V := (Set.toFinite S₂).toFinset
  have hFS₁_ne : FS₁.Nonempty := ⟨v₁, (Set.Finite.mem_toFinset _).mpr hv₁⟩
  have hFS₂_ne : FS₂.Nonempty := ⟨v₂, (Set.Finite.mem_toFinset _).mpr hv₂⟩
  have hFS₁_sub : (FS₁ : Set V) ⊆ S₁ := fun w hw ↦ (Set.Finite.mem_toFinset _).mp hw
  have hFS₂_sub : (FS₂ : Set V) ⊆ S₂ := fun w hw ↦ (Set.Finite.mem_toFinset _).mp hw
  have hres := centralizer_clique_mul_clique_weakModules hS₁ hS₂ hne hno
    hFS₁_ne hFS₂_ne hFS₁_sub hFS₂_sub
  let h₁ := diagGen Γ S₁ hS₁.isClique
  let h₂ := diagGen Γ S₂ hS₂.isClique
  have h12_eq : h₁ * h₂ =
      FS₁.noncommProd Γ.raagGen (fun _ hu _ hv hne' ↦ Γ.commute_raagGen_of_adj
        (hS₁.isClique (hFS₁_sub hu) (hFS₁_sub hv) hne')) *
      FS₂.noncommProd Γ.raagGen (fun _ hu _ hv hne' ↦ Γ.commute_raagGen_of_adj
        (hS₂.isClique (hFS₂_sub hu) (hFS₂_sub hv) hne')) := rfl
  rcases hres with ⟨_, _, _, _, hc_cent, _, _, hc_exp⟩
  rw [← h12_eq] at hc_cent hc_exp
  have hh₁₂_exp₁ : expSumHom Γ v₁ (h₁ * h₂) = Multiplicative.ofAdd 1 := by
    have hv₁₂ : v₁ ∉ S₂ := Set.disjoint_left.mp (hS₁.disjoint_of_ne hS₂ hne) hv₁
    simp [h₁, h₂, hv₁, hv₁₂]
  have hh₁₂_exp₂ : expSumHom Γ v₂ (h₁ * h₂) = Multiplicative.ofAdd 1 := by
    have hv₂₁ : v₂ ∉ S₁ := Set.disjoint_right.mp (hS₁.disjoint_of_ne hS₂ hne) hv₂
    simp [h₁, h₂, hv₂₁, hv₂]
  let R := abelianPredSpec Γ.RightAngledArtinGroup
  let G := Γ.RightAngledArtinGroup
  let Φ_H := (isPEDefinableIn_diagSubgroup P hS₁ hS₂ hne hno).choose
  have hΦ_H : ∀ a : Fin 1 → G, a ∈ {a : Fin 1 → G | a 0 ∈ diagSubgroup Γ S₁ S₂} ↔
      ∃ σ : ℕ → G, (∀ i : Fin 1, σ i.1 = a i) ∧ Φ_H.Satisfies P R σ :=
    fun a ↦ (isPEDefinableIn_diagSubgroup P hS₁ hS₂ hne hno).choose_spec a
  let Φ_cent := (Set.isPEDefinableIn_centralizer P R (h₁ * h₂)).choose
  have hΦ_cent : ∀ a : Fin 1 → G, a ∈ {a : Fin 1 → G | a 0 * (h₁ * h₂) = (h₁ * h₂) * a 0} ↔
      ∃ σ : ℕ → G, (∀ i : Fin 1, σ i.1 = a i) ∧ Φ_cent.Satisfies P R σ :=
    fun a ↦ (Set.isPEDefinableIn_centralizer P R (h₁ * h₂)).choose_spec a
  let Φ_R₁ := (isPEDefinableIn_relSet_weakModule P hS₁).choose
  have hΦ_R₁ : ∀ a : Fin 2 → G, a ∈ relSet (expSumHom Γ) S₁ ↔
      ∃ σ : ℕ → G, (∀ i : Fin 2, σ i.1 = a i) ∧ Φ_R₁.Satisfies P R σ :=
    fun a ↦ (isPEDefinableIn_relSet_weakModule P hS₁).choose_spec a
  let Φ_R₂ := (isPEDefinableIn_relSet_weakModule P hS₂).choose
  have hΦ_R₂ : ∀ a : Fin 2 → G, a ∈ relSet (expSumHom Γ) S₂ ↔
      ∃ σ : ℕ → G, (∀ i : Fin 2, σ i.1 = a i) ∧ Φ_R₂.Satisfies P R σ :=
    fun a ↦ (isPEDefinableIn_relSet_weakModule P hS₂).choose_spec a
  let conj : List (List ℕ × GroupEqFormula ι) :=
    [([0], Φ_H), ([1], Φ_H), ([2], Φ_cent), ([0, 2], Φ_R₁), ([1, 2], Φ_R₂)]
  refine isPEDefinableIn_exists_conjuncts P R 2 3 (by omega) conj ?_ fun a ↦ ?_
  · intro p hp u hu
    simp only [conj, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu <;> omega
  · simp only [Set.mem_ofPred_eq, conj, conjSat_cons, conjSat_nil, and_true,
      conjSat_singleton_pred P R hΦ_H [0] rfl,
      conjSat_singleton_pred P R hΦ_H [1] rfl,
      conjSat_singleton_pred P R hΦ_cent [2] rfl,
      conjSat_singleton_pred P R hΦ_R₁ [0, 2] rfl,
      conjSat_singleton_pred P R hΦ_R₂ [1, 2] rfl]
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, List.getElem_cons_zero,
      List.getElem_cons_succ, mem_relSet_iff]
    constructor
    · rintro ⟨ha0, ha1, heq⟩
      have ha0' := (mem_diagSubgroup_iff Γ S₁ S₂ (a 0)).mp ha0
      have ha1' := (mem_diagSubgroup_iff Γ S₁ S₂ (a 1)).mp ha1
      let t : ℤ := Multiplicative.toAdd (expSumHom Γ v₁ (a 0))
      refine ⟨fun k ↦ match k with | 0 => a 0 | 1 => a 1 | _ => (h₁ * h₂) ^ t,
        fun i ↦ by fin_cases i <;> rfl, ha0, ha1,
        (Commute.refl (h₁ * h₂)).zpow_left t |>.eq, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
      · change expSumHom Γ s (a 0) = expSumHom Γ s ((h₁ * h₂) ^ t)
        rw [ha0'.1 s hs v₁ hv₁]
        have hs₂ : s ∉ S₂ := Set.disjoint_left.mp (hS₁.disjoint_of_ne hS₂ hne) hs
        simp [h₁, h₂, hs, hs₂, t, ← ofAdd_zsmul]
      · change expSumHom Γ s (a 1) = expSumHom Γ s ((h₁ * h₂) ^ t)
        rw [ha1'.2 s hs v₂ hv₂, ← heq]
        have hs₁ : s ∉ S₁ := Set.disjoint_right.mp (hS₁.disjoint_of_ne hS₂ hne) hs
        simp [h₁, h₂, hs₁, hs, t, ← ofAdd_zsmul]
    · rintro ⟨σ, hσ, h0, h1, hcent, hrel₁, hrel₂⟩
      change σ 0 ∈ diagSubgroup Γ S₁ S₂ at h0
      change σ 1 ∈ diagSubgroup Γ S₁ S₂ at h1
      have hcent' : σ 2 * (h₁ * h₂) = (h₁ * h₂) * σ 2 := hcent
      have hs0 : σ 0 = a 0 := hσ 0
      have hs1 : σ 1 = a 1 := hσ 1
      rw [hs0] at h0
      rw [hs1] at h1
      refine ⟨h0, h1, ?_⟩
      have hz_cent : σ 2 ∈ Subgroup.centralizer {h₁ * h₂} :=
        Subgroup.mem_centralizer_singleton_iff.mpr hcent'
      rw [hc_cent, zpowers_sup_centralizer_parabolic_mem_iff] at hz_cent
      obtain ⟨t, p, hp, hσ2⟩ := hz_cent
      have hz₁ : expSumHom Γ v₁ (σ 2) = Multiplicative.ofAdd t := by
        rw [hσ2, map_mul, map_zpow, hh₁₂_exp₁, hc_exp p hp v₁ (Or.inl hv₁), mul_one, ← ofAdd_zsmul]
        simp
      have hz₂ : expSumHom Γ v₂ (σ 2) = Multiplicative.ofAdd t := by
        rw [hσ2, map_mul, map_zpow, hh₁₂_exp₂, hc_exp p hp v₂ (Or.inr hv₂), mul_one, ← ofAdd_zsmul]
        simp
      rw [← hs0, ← hs1]
      exact (hrel₁ v₁ hv₁).trans ((hz₁.trans hz₂.symm).trans (hrel₂ v₂ hv₂).symm)

/-! #### Erratum #4 Witness on `Γ₂`: `G' ∩ G_d ≠ G_d'` -/

/-- The 4-vertex graph `Γ₂` with edges `{0-1, 0-2, 1-2, 2-3}` (`S₁ = {0, 1}`, `S₂ = {3}`). -/
def gamma2Graph : SimpleGraph (Fin 4) where
  Adj i j := i ≠ j ∧ ((i.1 ≤ 2 ∧ j.1 ≤ 2) ∨ (i.1 = 2 ∧ j.1 = 3) ∨ (i.1 = 3 ∧ j.1 = 2))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by tauto⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

private instance : DecidableRel gamma2Graph.Adj := fun i j ↦ inferInstanceAs
  (Decidable (i ≠ j ∧ ((i.1 ≤ 2 ∧ j.1 ≤ 2) ∨ (i.1 = 2 ∧ j.1 = 3) ∨ (i.1 = 3 ∧ j.1 = 2))))

private def shiftFst (d : ℤ) : Equiv.Perm (ℤ × Fin 2) where
  toFun p := (p.1 + d, p.2)
  invFun p := (p.1 - d, p.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

private def flipZero : Equiv.Perm (ℤ × Fin 2) where
  toFun p := if p.1 = 0 then (0, p.2 + 1) else p
  invFun p := if p.1 = 0 then (0, p.2 + 1) else p
  left_inv p := by
    rcases p with ⟨n, b⟩
    by_cases hn : n = 0
    · subst hn; fin_cases b <;> rfl
    · simp [hn]
  right_inv p := by
    rcases p with ⟨n, b⟩
    by_cases hn : n = 0
    · subst hn; fin_cases b <;> rfl
    · simp [hn]

private def shiftPermSubgroup : Subgroup (Equiv.Perm (ℤ × Fin 2)) where
  carrier := {σ | ∃ d : ℤ, ∀ p : ℤ × Fin 2, (σ p).1 = p.1 + d}
  one_mem' := ⟨0, fun _ ↦ by simp⟩
  mul_mem' := by
    rintro σ₁ σ₂ ⟨d₁, h₁⟩ ⟨d₂, h₂⟩
    exact ⟨d₂ + d₁, fun p ↦ by simp [h₁, h₂, add_assoc]⟩
  inv_mem' := by
    rintro σ ⟨d, h⟩
    refine ⟨-d, fun p ↦ ?_⟩
    have hp := h (σ⁻¹ p)
    have hinv : σ (σ⁻¹ p) = p := by simp
    rw [hinv] at hp
    omega

private def shiftDistHom : shiftPermSubgroup →* Multiplicative ℤ where
  toFun σ := Multiplicative.ofAdd (σ.1 (0, 0)).1
  map_one' := rfl
  map_mul' := by
    rintro ⟨σ₁, d₁, h₁⟩ ⟨σ₂, d₂, h₂⟩
    apply Multiplicative.toAdd.injective
    have h10 : (σ₁ (0, 0)).1 = d₁ := by simpa using h₁ (0, 0)
    have h20 : (σ₂ (0, 0)).1 = d₂ := by simpa using h₂ (0, 0)
    have h12 : (σ₁ (σ₂ (0, 0))).1 = d₂ + d₁ := by
      rw [h₁ (σ₂ (0, 0)), h20]
    simp [h10, h20, h12, add_comm]

private lemma shiftDistHom_apply (σ : shiftPermSubgroup) :
    shiftDistHom σ = Multiplicative.ofAdd (σ.1 (0, 0)).1 := rfl

private def fiberPerm (σ : Equiv.Perm (ℤ × Fin 2)) (hσ : ∀ p : ℤ × Fin 2, (σ p).1 = p.1)
    (k : ℤ) : Equiv.Perm (Fin 2) where
  toFun b := (σ (k, b)).2
  invFun b := (σ⁻¹ (k, b)).2
  left_inv b := by
    dsimp only
    have hk : (σ (k, b)).1 = k := hσ (k, b)
    have hpair : (k, (σ (k, b)).2) = σ (k, b) := Prod.ext hk.symm rfl
    rw [hpair]
    simp
  right_inv b := by
    dsimp only
    have hk' : (σ⁻¹ (k, b)).1 = k := by
      have := hσ (σ⁻¹ (k, b))
      simpa using this.symm
    have hpair : (k, (σ⁻¹ (k, b)).2) = σ⁻¹ (k, b) := Prod.ext hk'.symm rfl
    rw [hpair]
    simp

private lemma fiberPerm_mul {σ₁ σ₂ : Equiv.Perm (ℤ × Fin 2)}
    (h₁ : ∀ p, (σ₁ p).1 = p.1) (h₂ : ∀ p, (σ₂ p).1 = p.1) (k : ℤ) :
    fiberPerm (σ₁ * σ₂) (fun p ↦ by simp [h₁, h₂]) k =
      fiberPerm σ₁ h₁ k * fiberPerm σ₂ h₂ k := by
  refine Equiv.Perm.ext fun b ↦ ?_
  simp only [Equiv.Perm.coe_mul, Function.comp_apply]
  have hk : (σ₂ (k, b)).1 = k := h₂ (k, b)
  have hpair : (k, (σ₂ (k, b)).2) = σ₂ (k, b) := Prod.ext hk.symm rfl
  change (σ₁ (σ₂ (k, b))).2 = (σ₁ (k, (σ₂ (k, b)).2)).2
  rw [hpair]

/-- **Erratum #4 Disproof on `Γ₂`**: `S₁ = {0, 1}` and `S₂ = {3}` are distinct non-adjacent
weak modules of `gamma2Graph`, `[raagGen 0, raagGen 3] ∈ G' ∩ G_d` has trivial abelianization
in `A(gamma2Graph)`, yet `[raagGen 0, raagGen 3] ∉ G_d'` (so its image in `Abelianization G_d`
is nontrivial). -/
theorem gamma2_diagSubgroup_commutator_witness :
    let S₁ : Set (Fin 4) := {0, 1}
    let S₂ : Set (Fin 4) := {3}
    let Gd := diagSubgroup gamma2Graph S₁ S₂
    let x := ⁅gamma2Graph.raagGen 0, gamma2Graph.raagGen 3⁆
    IsWeakModule gamma2Graph S₁ ∧ IsWeakModule gamma2Graph S₂ ∧ S₁ ≠ S₂ ∧
      (∀ u ∈ S₁, ∀ v ∈ S₂, ¬ gamma2Graph.Adj u v) ∧
      ∃ hx : x ∈ Gd,
        Group.Abelianization.of x = 1 ∧
        (⟨x, hx⟩ : Gd) ∉ commutator Gd ∧
        Group.Abelianization.of (⟨x, hx⟩ : Gd) ≠ 1 := by
  intro S₁ S₂ Gd x
  have h0_star : ∀ z : Fin 4, z ∈ closedStar gamma2Graph 0 ↔ z.1 ≤ 2 := fun z ↦ by
    rw [mem_closedStar_iff]
    fin_cases z <;> decide
  have h1_star : ∀ z : Fin 4, z ∈ closedStar gamma2Graph 1 ↔ z.1 ≤ 2 := fun z ↦ by
    rw [mem_closedStar_iff]
    fin_cases z <;> decide
  have h2_3 : (3 : Fin 4) ∈ closedStar gamma2Graph 2 := by
    rw [mem_closedStar_iff]; decide
  have h3_3 : (3 : Fin 4) ∈ closedStar gamma2Graph 3 := mem_closedStar_self _ _
  have h0_0 : (0 : Fin 4) ∈ closedStar gamma2Graph 0 := mem_closedStar_self _ _
  have h0_1 : (0 : Fin 4) ∈ closedStar gamma2Graph 1 := by
    rw [mem_closedStar_iff]; decide
  have h0_2 : (0 : Fin 4) ∈ closedStar gamma2Graph 2 := by
    rw [mem_closedStar_iff]; decide
  have h3_not_0 : (3 : Fin 4) ∉ closedStar gamma2Graph 0 := by
    rw [h0_star]; decide
  have h3_not_1 : (3 : Fin 4) ∉ closedStar gamma2Graph 1 := by
    rw [h1_star]; decide
  have h0_not_3 : (0 : Fin 4) ∉ closedStar gamma2Graph 3 := by
    rw [mem_closedStar_iff]; decide
  have hweak₁ : IsWeakModule gamma2Graph S₁ := by
    refine ⟨⟨0, by simp [S₁]⟩, fun u hu v hle ↦ ?_, fun u hu v hv ↦ ?_, fun T hmin hTeq hsub ↦ ?_⟩
    · rcases hu with rfl | rfl
      · ext z
        fin_cases v
        · exact Iff.rfl
        · exact (h1_star z).trans (h0_star z).symm
        · exact absurd (hle h2_3) h3_not_0
        · exact absurd (hle h3_3) h3_not_0
      · ext z
        fin_cases v
        · exact (h0_star z).trans (h1_star z).symm
        · exact Iff.rfl
        · exact absurd (hle h2_3) h3_not_1
        · exact absurd (hle h3_3) h3_not_1
    · ext z
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · rfl
      · exact (h0_star z).trans (h1_star z).symm
      · exact (h1_star z).trans (h0_star z).symm
      · rfl
    · apply Set.Subset.antisymm _ hsub
      intro w hwT
      have heq := hTeq w hwT 0 (hsub (by simp [S₁]))
      fin_cases w
      · simp [S₁]
      · simp [S₁]
      · exact absurd (heq ▸ h2_3) h3_not_0
      · exact absurd (heq.symm ▸ h0_0) h0_not_3
  have hweak₂ : IsWeakModule gamma2Graph S₂ := by
    refine ⟨⟨3, rfl⟩, fun u hu v hle ↦ ?_, fun u hu v hv ↦ by rw [hu, hv],
      fun T hmin hTeq hsub ↦ ?_⟩
    · rcases hu with rfl
      ext z
      fin_cases v
      · exact absurd (hle h0_0) h0_not_3
      · exact absurd (hle h0_1) h0_not_3
      · exact absurd (hle h0_2) h0_not_3
      · exact Iff.rfl
    · apply Set.Subset.antisymm _ hsub
      intro w hwT
      have heq := hTeq w hwT 3 (hsub rfl)
      fin_cases w
      · exact absurd (heq ▸ h0_0) h0_not_3
      · exact absurd (heq ▸ h0_1) h0_not_3
      · exact absurd (heq ▸ h0_2) h0_not_3
      · rfl
  have hne : S₁ ≠ S₂ := fun h ↦ by
    have : (0 : Fin 4) ∈ S₂ := h ▸ (by simp [S₁])
    simp [S₂] at this
  have hno : ∀ u ∈ S₁, ∀ v ∈ S₂, ¬ gamma2Graph.Adj u v := by
    intro u hu v hv
    rcases hu with rfl | rfl <;> rcases hv with rfl <;> decide
  have hx_comm : x ∈ commutator gamma2Graph.RightAngledArtinGroup :=
    commutator_eq_closure (G := gamma2Graph.RightAngledArtinGroup) ▸
      Subgroup.subset_closure ⟨gamma2Graph.raagGen 0, gamma2Graph.raagGen 3, rfl⟩
  have hx_mem : x ∈ Gd := commutator_le_diagSubgroup gamma2Graph S₁ S₂ hx_comm
  have hnot_comm : (⟨x, hx_mem⟩ : Gd) ∉ commutator Gd := by
    let genFn : Fin 4 → shiftPermSubgroup := fun i ↦ match i with
      | 0 => ⟨shiftFst 1, 1, fun _ ↦ rfl⟩
      | 1 => ⟨shiftFst (-1), -1, fun _ ↦ rfl⟩
      | 2 => ⟨1, 0, fun _ ↦ by simp⟩
      | 3 => ⟨flipZero, 0, fun p ↦ by
          by_cases hp : p.1 = 0 <;> simp [flipZero, hp]⟩
    have hcomm : ∀ {u v : Fin 4}, gamma2Graph.Adj u v → Commute (genFn u) (genFn v) := by
      intro u v hadj
      fin_cases u <;> fin_cases v <;>
        first
        | exact absurd hadj (by decide)
        | exact Commute.one_left _
        | exact Commute.one_right _
        | (ext p <;> simp [genFn, shiftFst])
    let f : gamma2Graph.RightAngledArtinGroup →* shiftPermSubgroup :=
      gamma2Graph.raagLift genFn hcomm
    have hf_shift : shiftDistHom.comp f =
        expSumHom gamma2Graph 0 * (expSumHom gamma2Graph 1)⁻¹ := by
      apply gamma2Graph.raag_hom_ext
      intro v
      rw [MonoidHom.comp_apply, MonoidHom.mul_apply, MonoidHom.inv_apply]
      dsimp only [f]
      rw [gamma2Graph.raagLift_raagGen]
      fin_cases v <;> apply Multiplicative.toAdd.injective <;>
        simp [shiftDistHom_apply, genFn, shiftFst, flipZero]
    have hf_pres : ∀ g ∈ Gd, ∀ p : ℤ × Fin 2, ((f g).1 p).1 = p.1 := by
      intro g hg p
      have hg' := (mem_diagSubgroup_iff gamma2Graph S₁ S₂ g).mp hg
      have h01 : expSumHom gamma2Graph 0 g = expSumHom gamma2Graph 1 g :=
        hg'.1 0 (by simp [S₁]) 1 (by simp [S₁])
      have hd : shiftDistHom (f g) = 1 := by
        have := DFunLike.congr_fun hf_shift g
        simpa [h01] using this
      obtain ⟨d, hd_eq⟩ := (f g).2
      have hd0 : d = 0 := by
        have h00 := hd_eq (0, 0)
        have hdist : ((f g).1 (0, 0)).1 = 0 := congrArg Multiplicative.toAdd hd
        omega
      simpa [hd0] using hd_eq p
    have hf_comm_triv : ∀ g₁ g₂ : Gd, (f ⁅g₁.1, g₂.1⁆).1 = 1 := by
      intro g₁ g₂
      have h₁ := hf_pres g₁.1 g₁.2
      have h₂ := hf_pres g₂.1 g₂.2
      have hinv₁ : ∀ q, ((f g₁.1).1⁻¹ q).1 = q.1 := fun q ↦ by
        have := h₁ ((f g₁.1).1⁻¹ q)
        simpa [Equiv.Perm.inv_def] using this.symm
      have hinv₂ : ∀ q, ((f g₂.1).1⁻¹ q).1 = q.1 := fun q ↦ by
        have := h₂ ((f g₂.1).1⁻¹ q)
        simpa [Equiv.Perm.inv_def] using this.symm
      have h12_fst : ∀ q, (((f g₁.1).1 * (f g₂.1).1) q).1 = q.1 := fun q ↦ by
        simp only [Equiv.Perm.coe_mul, Function.comp_apply, h₁, h₂]
      have h123_fst : ∀ q,
          (((f g₁.1).1 * (f g₂.1).1 * (f g₁.1).1⁻¹) q).1 = q.1 := fun q ↦ by
        rw [Equiv.Perm.coe_mul, Function.comp_apply, h12_fst, hinv₁]
      have hcomm_fst : ∀ q,
          (((f g₁.1).1 * (f g₂.1).1 * (f g₁.1).1⁻¹ * (f g₂.1).1⁻¹) q).1 = q.1 := fun q ↦ by
        rw [Equiv.Perm.coe_mul, Function.comp_apply, h123_fst, hinv₂]
      ext p
      · simp only [commutatorElement_def, map_mul, map_inv, Subgroup.coe_mul, InvMemClass.coe_inv,
          Equiv.Perm.coe_one, id_eq]
        exact hcomm_fst p
      · simp only [commutatorElement_def, map_mul, map_inv, Subgroup.coe_mul, InvMemClass.coe_inv,
          Equiv.Perm.coe_one, id_eq]
        let α : Equiv.Perm (Fin 2) := fiberPerm (f g₁.1).1 h₁ p.1
        let β : Equiv.Perm (Fin 2) := fiberPerm (f g₂.1).1 h₂ p.1
        have hprod : fiberPerm ((f g₁.1).1 * (f g₂.1).1 * (f g₁.1).1⁻¹ * (f g₂.1).1⁻¹)
            hcomm_fst p.1 =
            α * β * (fiberPerm (f g₁.1).1⁻¹ hinv₁ p.1) * (fiberPerm (f g₂.1).1⁻¹ hinv₂ p.1) := by
          rw [fiberPerm_mul h123_fst hinv₂, fiberPerm_mul h12_fst hinv₁, fiberPerm_mul h₁ h₂]
        have hinv_eq₁ : fiberPerm (f g₁.1).1⁻¹ hinv₁ p.1 = α⁻¹ := by
          ext b; rfl
        have hinv_eq₂ : fiberPerm (f g₂.1).1⁻¹ hinv₂ p.1 = β⁻¹ := by
          ext b; rfl
        rw [hinv_eq₁, hinv_eq₂] at hprod
        have hfin2 : ∀ a b : Equiv.Perm (Fin 2), a * b * a⁻¹ * b⁻¹ = 1 := by decide
        have h1 : (fiberPerm ((f g₁.1).1 * (f g₂.1).1 * (f g₁.1).1⁻¹ * (f g₂.1).1⁻¹)
            hcomm_fst p.1) p.2 = p.2 := by
          rw [hprod, hfin2 α β]; rfl
        exact congrArg Fin.val h1
    intro hmem
    have hf_sub : commutator Gd ≤
        ((MonoidHom.comp f Gd.subtype).ker : Subgroup Gd) := by
      rw [commutator_eq_closure, Subgroup.closure_le]
      rintro y ⟨g₁, g₂, rfl⟩
      rw [SetLike.mem_coe, MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.coe_subtype,
        Subtype.ext_iff]
      exact hf_comm_triv g₁ g₂
    have hx_ker := hf_sub hmem
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.coe_subtype] at hx_ker
    have hx00 := congrArg (fun σ : shiftPermSubgroup ↦ σ.1 (0, 0)) hx_ker
    have hx_val : (f x).1 (0, 0) = (0, 1) := by
      dsimp only [x, f]
      simp only [commutatorElement_def, map_mul, map_inv, gamma2Graph.raagLift_raagGen]
      simp [genFn, shiftFst, flipZero]
    rw [hx_val] at hx00
    exact absurd hx00 (by decide)
  refine ⟨hweak₁, hweak₂, hne, hno, hx_mem, Group.Abelianization.commutator_le_ker _ hx_comm,
    hnot_comm, fun h1 ↦ hnot_comm ?_⟩
  rw [← Group.Abelianization.ker_of]
  exact h1

end DiagSubgroup

end Papers.arxiv_2204_13946.RAAGs
