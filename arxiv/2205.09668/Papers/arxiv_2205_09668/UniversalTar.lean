module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Novi H. Bong, Joshua Carlson, Bryan Curtis,
Ruth Haas, and Leslie Hogben, "Isomorphisms and properties of TAR reconfiguration graphs for
zero forcing and other X-set parameters", arXiv:2205.09668 (v1),
https://arxiv.org/abs/2205.09668v1. Original paper copyright (c) 2022 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_09668.Defs

/-!
# Universal TAR Properties, Disjoint Unions, and Connectivity Thresholds (`arXiv:2205.09668`)

This module establishes the universal structural properties of $X$-TAR reconfiguration graphs and
connectivity thresholds studied by Bong, Carlson, Curtis, Haas, and Hogben in *Isomorphisms and
properties of TAR reconfiguration graphs for zero forcing and other $X$-set parameters*
(`arXiv:2205.09668v1`):

1. **Disjoint union Cartesian product (Section 2.4, Proposition 2.33 & Corollary 2.34)**:
   - `XSetParam.xtarSumIso` and `ztarSumIso`:
     $\mathscr{X}^{\mathrm{TAR}}(G_1 \sqcup G_2) \cong
      \mathscr{X}^{\mathrm{TAR}}(G_1) \mathbin{\square} \mathscr{X}^{\mathrm{TAR}}(G_2)$.
2. **Connectivity persistence above $\overline{X}(G)$ (Proposition 3.1 & Corollary 3.2)**:
   - Upward persistence of connectivity above $\overline{X}(G)$, equality
     $x_0(G) = \overline{X}(G) + 1$ on isolate-free graphs, $\underline{x_0}(G) > \overline{X}(G)
     \implies \underline{x_0}(G) = x_0(G)$, and the isolate counterexample on $\overline{K_2}$.
3. **Universal degree, hypercube, and non-isomorphism theorems (Section 1.2, Theorem 1.7 &
   Corollary 1.8)**:
   - Maximum degree $n$, minimum degree $n - \overline{Z}(G)$, bounds
     $\overline{Z}(G) + 1 \le z_0(G) \le \min\{\overline{Z}(G) + Z(G), n\}$, $Z(G) = 1 \implies
     z_0(G) = \overline{Z}(G) + 1$, induced hypercube embedding and bipartiteness of
     $\mathscr{Z}_k^{\mathrm{TAR}}(G)$, non-isomorphism with any hypercube $Q_t$, and
     $\mathscr{Z}^{\mathrm{TAR}}(G) \not\cong K_2$.

All proofs hold under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

- **Section 3, Proposition 3.1 (`main.tex:853–858`) and Corollary 3.2 (`main.tex:862–866`)**:
  The middle clause ("If $\mathscr{X}_{\overline{X}(G)+1}^{\mathrm{TAR}}(G)$ is connected, then
  $x_0(G) = \overline{X}(G) + 1$") relies on the lower bound $\overline{X}(G) + 1 \le x_0(G)$ from
  Theorem 1.7(3), which requires $G$ to have no isolated vertices. On $G = \overline{K_2}$
  (`⊥ : SimpleGraph (Fin 2)`), $\overline{Z}(G) = 2$ and $\mathscr{Z}_3^{\mathrm{TAR}}(G)$ is
  connected ($1$ vertex), whereas $z_0(G) = 2 \ne 3 = \overline{Z}(G) + 1$
  (`counterexample_zConnNumber_bot_fin_two`). We prove the middle clause under the isolate-free
  hypothesis `∀ v, ¬ G.IsIsolated v` (`XSetParam.xConnNumber_eq_upperXNumber_add_one`,
  `zConnNumber_eq_upperZeroForcingNumber_add_one`), while the first and third clauses hold
  unconditionally for all finite nonempty graphs.
-/

public section

namespace Papers.arxiv_2205_09668

open SimpleGraph

universe u

/-! ### 1. Disjoint Union Is Cartesian Product (Proposition 2.33 & Corollary 2.34) -/

section DisjointUnionCartesian

/-- **Proposition 2.33** (`\label{disjoin - cartesian-u}`, `main.tex:793–803`):
for any $X$-set parameter `X` and disjoint union `G₁ ⊕g G₂`,
$\mathscr{X}^{\mathrm{TAR}}(G_1 \sqcup G_2) \cong
 \mathscr{X}^{\mathrm{TAR}}(G_1) \mathbin{\square} \mathscr{X}^{\mathrm{TAR}}(G_2)$. -/
def XSetParam.xtarSumIso (X : XSetParam.{u}) {V W : Type u}
    (G₁ : SimpleGraph V) (G₂ : SimpleGraph W) :
    X.xtar (G₁ ⊕g G₂) ≃g X.xtar G₁ □ X.xtar G₂ where
  toFun S :=
    (⟨Sum.inl ⁻¹' S.1, ((X.isXSet_sum_iff G₁ G₂ S.1).mp S.2).1⟩,
     ⟨Sum.inr ⁻¹' S.1, ((X.isXSet_sum_iff G₁ G₂ S.1).mp S.2).2⟩)
  invFun P :=
    ⟨Sum.inl '' P.1.1 ∪ Sum.inr '' P.2.1, by
      rw [X.isXSet_sum_iff]
      have h₁ : Sum.inl ⁻¹' (Sum.inl '' P.1.1 ∪ Sum.inr '' P.2.1) = P.1.1 := by ext x; simp
      have h₂ : Sum.inr ⁻¹' (Sum.inl '' P.1.1 ∪ Sum.inr '' P.2.1) = P.2.1 := by ext y; simp
      exact ⟨by rw [h₁]; exact P.1.2, by rw [h₂]; exact P.2.2⟩⟩
  left_inv S := by
    ext (v | w) <;> simp
  right_inv P := by
    ext <;> simp
  map_rel_iff' {S T} := by
    change (X.xtar G₁ □ X.xtar G₂).Adj
      (⟨Sum.inl ⁻¹' S.1, _⟩, ⟨Sum.inr ⁻¹' S.1, _⟩)
      (⟨Sum.inl ⁻¹' T.1, _⟩, ⟨Sum.inr ⁻¹' T.1, _⟩) ↔ (X.xtar (G₁ ⊕g G₂)).Adj S T
    rw [boxProd_adj, X.xtar_adj_iff_exists_singleton, X.xtar_adj_iff_exists_singleton,
      X.xtar_adj_iff_exists_singleton]
    simp only [Subtype.ext_iff]
    constructor
    · rintro (⟨⟨v, hv⟩, hr⟩ | ⟨⟨w, hw⟩, hl⟩)
      · refine ⟨.inl v, Set.ext fun z ↦ ?_⟩
        rcases z with x | y
        · have hx := Set.ext_iff.mp hv x
          simpa [Set.mem_symmDiff] using hx
        · have hy : (.inr y ∈ S.1) ↔ (.inr y ∈ T.1) := Set.ext_iff.mp hr y
          simp only [Set.mem_symmDiff, Set.mem_singleton_iff, Sum.inr_ne_inl, iff_false]
          rintro (⟨h1, h2⟩ | ⟨h2, h1⟩)
          · exact h2 (hy.mp h1)
          · exact h1 (hy.mpr h2)
      · refine ⟨.inr w, Set.ext fun z ↦ ?_⟩
        rcases z with x | y
        · have hx : (.inl x ∈ S.1) ↔ (.inl x ∈ T.1) := Set.ext_iff.mp hl x
          simp only [Set.mem_symmDiff, Set.mem_singleton_iff, Sum.inl_ne_inr, iff_false]
          rintro (⟨h1, h2⟩ | ⟨h2, h1⟩)
          · exact h2 (hx.mp h1)
          · exact h1 (hx.mpr h2)
        · have hy := Set.ext_iff.mp hw y
          simpa [Set.mem_symmDiff] using hy
    · rintro ⟨v | w, hvw⟩
      · refine Or.inl ⟨⟨v, Set.ext fun x ↦ ?_⟩, Set.ext fun y ↦ ?_⟩
        · have hx := Set.ext_iff.mp hvw (.inl x)
          simpa [Set.mem_symmDiff] using hx
        · have hy := Set.ext_iff.mp hvw (.inr y)
          simp only [Set.mem_symmDiff, Set.mem_singleton_iff, Sum.inr_ne_inl, iff_false,
            not_or, not_and, Classical.not_not] at hy
          exact ⟨hy.1, hy.2⟩
      · refine Or.inr ⟨⟨w, Set.ext fun y ↦ ?_⟩, Set.ext fun x ↦ ?_⟩
        · have hy := Set.ext_iff.mp hvw (.inr y)
          simpa [Set.mem_symmDiff] using hy
        · have hx := Set.ext_iff.mp hvw (.inl x)
          simp only [Set.mem_symmDiff, Set.mem_singleton_iff, Sum.inl_ne_inr, iff_false,
            not_or, not_and, Classical.not_not] at hx
          exact ⟨hx.1, hx.2⟩

/-- **Corollary 2.34** (`\label{disjoin - cartesian}`, `main.tex:807–809`):
$\mathscr{Z}^{\mathrm{TAR}}(G_1 \sqcup G_2) \cong
 \mathscr{Z}^{\mathrm{TAR}}(G_1) \mathbin{\square} \mathscr{Z}^{\mathrm{TAR}}(G_2)$. -/
def ztarSumIso {V W : Type u} (G₁ : SimpleGraph V) (G₂ : SimpleGraph W) :
    ztar (G₁ ⊕g G₂) ≃g ztar G₁ □ ztar G₂ :=
  zeroForcingParam.xtarSumIso G₁ G₂

end DisjointUnionCartesian

/-! ### 2. Connectivity Persistence Above $\overline{X}(G)$ (Proposition 3.1 & Corollary 3.2) -/

section UpperConnPersistence

namespace XSetParam

variable (X : XSetParam.{u}) {V : Type u}

/-- **Proposition 3.1, Clause 1** (`\label{p:upper-con}`, `main.tex:853–858`):
if `X.xtarLe G k` is connected for some `k > X.upperXNumber G`, then `X.xtarLe G k'` is connected
for every `k' ≥ k` and `X.xConnNumber G ≤ k`. -/
theorem connected_xtarLe_of_connected_of_upperXNumber_lt [Finite V] {G : SimpleGraph V}
    {k : ℕ} (hk : X.upperXNumber G < k) (hconn : (X.xtarLe G k).Connected) :
    (∀ k' : ℕ, k ≤ k' → (X.xtarLe G k').Connected) ∧ X.xConnNumber G ≤ k := by
  have hall : ∀ k' : ℕ, k ≤ k' → (X.xtarLe G k').Connected := by
    intro k' hkk'
    obtain ⟨U₀⟩ := hconn.nonempty
    let W₀ : {A : Set V // X.IsXSet G A ∧ A.ncard ≤ k'} :=
      (X.xtarLeMonoEmbedding G hkk') U₀
    have : Nonempty {A : Set V // X.IsXSet G A ∧ A.ncard ≤ k'} := ⟨W₀⟩
    refine ⟨fun S₁' S₂' ↦ ?_⟩
    obtain ⟨M₁, hM₁sub, hM₁min⟩ := X.exists_subset_isMinimalXSet S₁'.2.1
    obtain ⟨M₂, hM₂sub, hM₂min⟩ := X.exists_subset_isMinimalXSet S₂'.2.1
    have hM₁k : M₁.ncard ≤ k := (X.ncard_le_upperXNumber hM₁min).trans hk.le
    have hM₂k : M₂.ncard ≤ k := (X.ncard_le_upperXNumber hM₂min).trans hk.le
    let S₁ : {A : Set V // X.IsXSet G A ∧ A.ncard ≤ k} := ⟨M₁, hM₁min.isXSet, hM₁k⟩
    let S₂ : {A : Set V // X.IsXSet G A ∧ A.ncard ≤ k} := ⟨M₂, hM₂min.isXSet, hM₂k⟩
    have hmid : (X.xtarLe G k').Reachable
        ((X.xtarLeMonoEmbedding G hkk') S₁) ((X.xtarLeMonoEmbedding G hkk') S₂) :=
      (hconn S₁ S₂).map (X.xtarLeMonoEmbedding G hkk').toHom
    have hp₁ : (X.xtarLe G k').Reachable ((X.xtarLeMonoEmbedding G hkk') S₁) S₁' :=
      X.reachable_xtarLe_of_subset (by simpa using hM₁sub)
    have hp₂ : (X.xtarLe G k').Reachable ((X.xtarLeMonoEmbedding G hkk') S₂) S₂' :=
      X.reachable_xtarLe_of_subset (by simpa using hM₂sub)
    exact hp₁.symm.trans (hmid.trans hp₂)
  refine ⟨hall, ?_⟩
  by_cases hkn : k ≤ Nat.card V
  · exact (X.xConnNumber_le_iff hkn).mpr fun i hki _ ↦ hall i hki
  · exact (X.xConnNumber_le_natCard G).trans (Nat.le_of_not_ge hkn)

/-- On a finite nonempty graph with no isolated vertices, every minimal $X$-set of cardinality `k`
is isolated in `X.xtarLe G k`, and `G` has at least two distinct minimal $X$-sets; in particular
`X.xtarLe G (X.upperXNumber G)` is disconnected and `X.upperXNumber G + 1 ≤ X.xConnNumber G`. -/
theorem not_connected_xtarLe_upperXNumber [Finite V] [Nonempty V] {G : SimpleGraph V}
    (hiso : ∀ v : V, ¬ G.IsIsolated v) : ¬ (X.xtarLe G (X.upperXNumber G)).Connected := by
  intro hconn
  obtain ⟨M, hMmin, hMcard⟩ := X.exists_isMinimalXSet_ncard_eq G
  have hMne : M.Nonempty :=
    Set.nonempty_iff_ne_empty.mpr fun h0 ↦ X.not_isXSet_empty G (h0 ▸ hMmin.isXSet)
  obtain ⟨v, hvM⟩ := hMne
  obtain ⟨M', hM'sub, hM'min⟩ :=
    X.exists_subset_isMinimalXSet (X.isXSet_compl_singleton_of_not_isIsolated (hiso v))
  have hvM' : v ∉ M' := fun hv ↦ hM'sub hv rfl
  have hne : M ≠ M' := fun h ↦ hvM' (h ▸ hvM)
  let uM : {A : Set V // X.IsXSet G A ∧ A.ncard ≤ X.upperXNumber G} :=
    ⟨M, hMmin.isXSet, hMcard.le⟩
  let uM' : {A : Set V // X.IsXSet G A ∧ A.ncard ≤ X.upperXNumber G} :=
    ⟨M', hM'min.isXSet, X.ncard_le_upperXNumber hM'min⟩
  have hne_u : uM ≠ uM' := fun h ↦ hne (congrArg Subtype.val h)
  obtain ⟨p⟩ := hconn uM uM'
  generalize hv : uM' = v at p
  cases p with
  | nil => exact hne_u hv.symm
  | @cons _ w _ hadj _ =>
    rcases (X.xtarLe_adj_iff_insert.mp hadj) with ⟨x, hxM, hw⟩ | ⟨x, hxw, hM⟩
    · have hcard_w : w.1.ncard = X.upperXNumber G + 1 := by
        rw [hw, Set.ncard_insert_of_notMem hxM (Set.toFinite M), hMcard]
      exact absurd w.2.2 (by omega)
    · change M = insert x w.1 at hM
      have hss : w.1 ⊂ M := by
        rw [hM]
        exact ⟨Set.subset_insert x w.1, fun h ↦ hxw (h (Set.mem_insert x w.1))⟩
      exact ((X.isMinimalXSet_iff G M).mp hMmin).2 w.1 hss w.2.1

/-- Universal lower bound $\overline{X}(G) + 1 \le x_0(G)$ on isolate-free graphs. -/
theorem upperXNumber_add_one_le_xConnNumber [Finite V] [Nonempty V] {G : SimpleGraph V}
    (hiso : ∀ v : V, ¬ G.IsIsolated v) : X.upperXNumber G + 1 ≤ X.xConnNumber G := by
  by_contra hlt
  have hle : X.xConnNumber G ≤ X.upperXNumber G := by omega
  exact X.not_connected_xtarLe_upperXNumber hiso (X.connected_xtarLe_of_xConnNumber_le hle)

/-- **Proposition 3.1, Clause 2** (`\label{p:upper-con}`, `main.tex:854`; repaired with
`∀ v, ¬ G.IsIsolated v`, see `README.md#formalization-notes`): if `G` has no isolated vertices and
`X.xtarLe G (X.upperXNumber G + 1)` is connected, then `X.xConnNumber G = X.upperXNumber G + 1`. -/
theorem xConnNumber_eq_upperXNumber_add_one [Finite V] [Nonempty V] {G : SimpleGraph V}
    (hiso : ∀ v : V, ¬ G.IsIsolated v)
    (hconn : (X.xtarLe G (X.upperXNumber G + 1)).Connected) :
    X.xConnNumber G = X.upperXNumber G + 1 :=
  le_antisymm
    ((X.connected_xtarLe_of_connected_of_upperXNumber_lt (Nat.lt_succ_self _) hconn).2)
    (X.upperXNumber_add_one_le_xConnNumber hiso)

/-- **Proposition 3.1, Clause 3** (`\label{p:upper-con}`, `main.tex:854`):
if `X.upperXNumber G < X.lowerXConnNumber G`, then `X.lowerXConnNumber G = X.xConnNumber G`. -/
theorem lowerXConnNumber_eq_xConnNumber_of_upperXNumber_lt [Finite V] {G : SimpleGraph V}
    (hlt : X.upperXNumber G < X.lowerXConnNumber G) :
    X.lowerXConnNumber G = X.xConnNumber G :=
  le_antisymm (X.lowerXConnNumber_le_xConnNumber G)
    ((X.connected_xtarLe_of_connected_of_upperXNumber_lt hlt
      (X.connected_xtarLe_lowerXConnNumber G)).2)

end XSetParam

/-- **Corollary 3.2, Clause 1** (`\label{c:upper-con-z}`, `main.tex:862–863`):
if `ztarLe G k` is connected for some `k > G.upperZeroForcingNumber`, then `ztarLe G k'` is
connected for every `k' ≥ k` and `zConnNumber G ≤ k`. -/
theorem connected_ztarLe_of_connected_of_upperZeroForcingNumber_lt {V : Type u} [Finite V]
    {G : SimpleGraph V} {k : ℕ} (hk : G.upperZeroForcingNumber < k)
    (hconn : (ztarLe G k).Connected) :
    (∀ k' : ℕ, k ≤ k' → (ztarLe G k').Connected) ∧ zConnNumber G ≤ k :=
  zeroForcingParam.connected_xtarLe_of_connected_of_upperXNumber_lt
    (by simpa using hk) hconn

/-- **Corollary 3.2, Clause 2** (`\label{c:upper-con-z}`, `main.tex:864`; repaired with
`∀ v, ¬ G.IsIsolated v`, see `README.md#formalization-notes`): if `G` has no isolated vertices and
`ztarLe G (G.upperZeroForcingNumber + 1)` is connected, then
`zConnNumber G = G.upperZeroForcingNumber + 1`. -/
theorem zConnNumber_eq_upperZeroForcingNumber_add_one {V : Type u} [Finite V] [Nonempty V]
    {G : SimpleGraph V} (hiso : ∀ v : V, ¬ G.IsIsolated v)
    (hconn : (ztarLe G (G.upperZeroForcingNumber + 1)).Connected) :
    zConnNumber G = G.upperZeroForcingNumber + 1 := by
  change (zeroForcingParam.xtarLe G (G.upperZeroForcingNumber + 1)).Connected at hconn
  rw [← zeroForcingParam_upperXNumber] at hconn ⊢
  exact zeroForcingParam.xConnNumber_eq_upperXNumber_add_one hiso hconn

/-- **Corollary 3.2, Clause 3** (`\label{c:upper-con-z}`, `main.tex:865`):
if `G.upperZeroForcingNumber < lowerZConnNumber G`, then `lowerZConnNumber G = zConnNumber G`. -/
theorem lowerZConnNumber_eq_zConnNumber_of_upperZeroForcingNumber_lt {V : Type u} [Finite V]
    {G : SimpleGraph V} (hlt : G.upperZeroForcingNumber < lowerZConnNumber G) :
    lowerZConnNumber G = zConnNumber G := by
  rw [lowerZConnNumber_def, ← zeroForcingParam_upperXNumber] at hlt
  exact zeroForcingParam.lowerXConnNumber_eq_xConnNumber_of_upperXNumber_lt hlt

/-- **Counterexample (`README.md#formalization-notes`)** to Proposition 3.1 / Corollary 3.2 middle
clause without the
isolate-free hypothesis: on $G = \overline{K_2}$ (`⊥ : SimpleGraph (Fin 2)`), `Fin 2` is finite and
nonempty, $\overline{Z}(G) = 2$, and $\mathscr{Z}_3^{\mathrm{TAR}}(G)$ is connected, yet
$z_0(G) = 2 \ne 3 = \overline{Z}(G) + 1$. -/
theorem counterexample_zConnNumber_bot_fin_two :
    let G := (⊥ : SimpleGraph (Fin 2))
    G.upperZeroForcingNumber = 2 ∧
      (ztarLe G (G.upperZeroForcingNumber + 1)).Connected ∧
      zConnNumber G = 2 ∧
      zConnNumber G ≠ G.upperZeroForcingNumber + 1 := by
  dsimp only
  have hbar : (⊥ : SimpleGraph (Fin 2)).upperZeroForcingNumber = 2 := by
    simp [upperZeroForcingNumber_bot]
  have hconn3 : (ztarLe (⊥ : SimpleGraph (Fin 2)) 3).Connected :=
    zeroForcingParam.connected_xtarLe_of_natCard_le (by simp)
  have hconn2 : (ztarLe (⊥ : SimpleGraph (Fin 2)) 2).Connected :=
    zeroForcingParam.connected_xtarLe_of_natCard_le (by simp)
  have hzle2 : zConnNumber (⊥ : SimpleGraph (Fin 2)) ≤ 2 := by
    rw [zConnNumber_def, zeroForcingParam.xConnNumber_le_iff (by simp)]
    intro i hi2 hile2
    have hi : i = 2 := by
      have : Nat.card (Fin 2) = 2 := by simp
      omega
    exact hi ▸ hconn2
  have hzge2 : 2 ≤ zConnNumber (⊥ : SimpleGraph (Fin 2)) := by
    have h1 := zeroForcingParam.xNumber_le_lowerXConnNumber (⊥ : SimpleGraph (Fin 2))
    have h2 := zeroForcingParam.lowerXConnNumber_le_xConnNumber (⊥ : SimpleGraph (Fin 2))
    have hZ' : zeroForcingParam.xNumber (⊥ : SimpleGraph (Fin 2)) = 2 := by
      rw [zeroForcingParam_xNumber]
      apply le_antisymm
        (by simpa [Nat.card_fin] using (⊥ : SimpleGraph (Fin 2)).zeroForcingNumber_le_natCard)
      rw [le_zeroForcingNumber_iff]
      intro B hB
      rw [(zeroForcingParam.isXSet_bot_iff B).mp hB, Set.ncard_univ, Nat.card_fin]
    rw [zConnNumber_def]
    omega
  have hz : zConnNumber (⊥ : SimpleGraph (Fin 2)) = 2 := le_antisymm hzle2 hzge2
  exact ⟨hbar, by rw [hbar]; exact hconn3, hz, by omega⟩

end UpperConnPersistence

/-! ### 3. Universal TAR Degrees, Hypercube Embeddings, and Theorem 1.7 / Corollary 1.8 -/

section UniversalTarProperties

private lemma insert_sdiff_self_of_mem {α : Type*} {s : Set α} {a : α} (ha : a ∈ s) :
    s = insert a (s \ {a}) := by
  ext z
  by_cases hza : z = a
  · simp [hza, ha]
  · simp [hza]

private lemma eq_of_symmDiff_eq {α : Type*} (s a b : Set α)
    (h : symmDiff s a = symmDiff s b) : a = b := by
  rw [← symmDiff_symmDiff_cancel_left s a, h, symmDiff_symmDiff_cancel_left]

namespace XSetParam

variable (X : XSetParam.{u}) {V W : Type u}

/-- Every neighbor `T` of `S` in `X.xtar G` determines a unique toggled vertex in `symmDiff S T`,
giving an injection from `(X.xtar G).neighborSet S` into `V`. -/
theorem ncard_neighborSet_xtar_le_natCard [Finite V] (G : SimpleGraph V)
    (S : {A : Set V // X.IsXSet G A}) :
    ((X.xtar G).neighborSet S).ncard ≤ Nat.card V := by
  classical
  let f : {T : {A : Set V // X.IsXSet G A} // T ∈ (X.xtar G).neighborSet S} → V :=
    fun T ↦ Classical.choose (X.xtar_adj_iff_exists_singleton.mp T.2)
  have hinj : Function.Injective f := by
    intro T₁ T₂ h
    have h₁ : symmDiff S.1 T₁.1 = {f T₁} :=
      Classical.choose_spec (X.xtar_adj_iff_exists_singleton.mp T₁.2)
    have h₂ : symmDiff S.1 T₂.1 = {f T₂} :=
      Classical.choose_spec (X.xtar_adj_iff_exists_singleton.mp T₂.2)
    have hsd : symmDiff S.1 T₁.1 = symmDiff S.1 T₂.1 := by rw [h₁, h₂, h]
    exact Subtype.ext (Subtype.ext (eq_of_symmDiff_eq S.1 T₁.1 T₂.1 hsd))
  rw [← Nat.card_coe_set_eq]
  exact Nat.card_le_card_of_injective f hinj

/-- On an isolate-free graph, `Set.univ` has exact degree `Nat.card V` in `X.xtar G`. -/
theorem ncard_neighborSet_xtar_univ [Finite V] {G : SimpleGraph V}
    (hiso : ∀ v : V, ¬ G.IsIsolated v) :
    ((X.xtar G).neighborSet ⟨Set.univ, X.isXSet_univ G⟩).ncard = Nat.card V := by
  apply le_antisymm (X.ncard_neighborSet_xtar_le_natCard G _)
  let g : V → {A : Set V // X.IsXSet G A} :=
    fun v ↦ ⟨{v}ᶜ, X.isXSet_compl_singleton_of_not_isIsolated (hiso v)⟩
  have hmem : Set.range g ⊆ (X.xtar G).neighborSet ⟨Set.univ, X.isXSet_univ G⟩ := by
    rintro _ ⟨v, rfl⟩
    change (X.xtar G).Adj ⟨Set.univ, _⟩ (g v)
    rw [X.xtar_adj_iff_insert]
    exact Or.inr ⟨v, by simp [g], by ext z; by_cases hzv : z = v <;> simp [g, hzv]⟩
  have hinj : Function.Injective g := fun v₁ v₂ h ↦ by
    have hc : ({v₁}ᶜ : Set V) = {v₂}ᶜ := congrArg Subtype.val h
    have hs : ({v₁} : Set V) = {v₂} := compl_injective hc
    exact Set.singleton_eq_singleton_iff.mp hs
  have hcard : (Set.range g).ncard = Nat.card V := by
    rw [← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ]
  exact hcard ▸ Set.ncard_le_ncard hmem (Set.toFinite _)

/-- If `S` is a minimal $X$-set, its degree in `X.xtar G` is `Nat.card V - S.ncard`. -/
theorem ncard_neighborSet_xtar_of_isMinimalXSet [Finite V] {G : SimpleGraph V}
    {S : {A : Set V // X.IsXSet G A}} (hmin : X.IsMinimalXSet G S.1) :
    ((X.xtar G).neighborSet S).ncard = Nat.card V - S.1.ncard := by
  let g : {x : V // x ∉ S.1} → {A : Set V // X.IsXSet G A} :=
    fun x ↦ ⟨insert x.1 S.1, X.mono S.2 (Set.subset_insert x.1 S.1)⟩
  have hrange : (X.xtar G).neighborSet S = Set.range g := by
    ext T
    simp only [Set.mem_range]
    refine ⟨fun hadj ↦ ?_, ?_⟩
    · rcases (X.xtar_adj_iff_insert.mp hadj) with ⟨x, hxS, hT⟩ | ⟨x, hxT, hS⟩
      · exact ⟨⟨x, hxS⟩, Subtype.ext hT.symm⟩
      · have hss : T.1 ⊂ S.1 := by
          rw [hS]
          exact ⟨Set.subset_insert x T.1, fun h ↦ hxT (h (Set.mem_insert x T.1))⟩
        exact (((X.isMinimalXSet_iff G S.1).mp hmin).2 T.1 hss T.2).elim
    · rintro ⟨⟨x, hxS⟩, rfl⟩
      exact X.xtar_adj_iff_insert.mpr (Or.inl ⟨x, hxS, rfl⟩)
  have hinj : Function.Injective g := fun ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ h ↦ by
    have hins : insert x₁ S.1 = insert x₂ S.1 := congrArg Subtype.val h
    have hx₁m : x₁ ∈ insert x₂ S.1 := hins ▸ Set.mem_insert x₁ S.1
    rcases hx₁m with rfl | hx₁S
    · rfl
    · exact (hx₁ hx₁S).elim
  rw [hrange, ← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ]
  have hc : Nat.card {x : V // x ∉ S.1} = S.1ᶜ.ncard := Nat.card_coe_set_eq S.1ᶜ
  have hsum := Set.ncard_add_ncard_compl S.1
  omega

/-- If `S` is not a minimal $X$-set, its degree in `X.xtar G` is at least
`Nat.card V - S.ncard + 1`. -/
theorem ncard_neighborSet_xtar_gt_of_not_isMinimalXSet [Finite V] {G : SimpleGraph V}
    {S : {A : Set V // X.IsXSet G A}} (hnotmin : ¬ X.IsMinimalXSet G S.1) :
    Nat.card V - S.1.ncard + 1 ≤ ((X.xtar G).neighborSet S).ncard := by
  have hex : ∃ y ∈ S.1, X.IsXSet G (S.1 \ {y}) := by
    by_contra hno
    exact hnotmin ((X.isMinimalXSet_iff_sdiff_singleton G S.1).mpr
      ⟨S.2, fun y hy hX ↦ hno ⟨y, hy, hX⟩⟩)
  obtain ⟨y, hyS, hyX⟩ := hex
  let T₀ : {A : Set V // X.IsXSet G A} := ⟨S.1 \ {y}, hyX⟩
  let g : {x : V // x ∉ S.1} → {A : Set V // X.IsXSet G A} :=
    fun x ↦ ⟨insert x.1 S.1, X.mono S.2 (Set.subset_insert x.1 S.1)⟩
  have hT₀mem : T₀ ∈ (X.xtar G).neighborSet S := by
    change (X.xtar G).Adj S T₀
    rw [X.xtar_adj_iff_insert]
    exact Or.inr ⟨y, fun h ↦ h.2 rfl, insert_sdiff_self_of_mem hyS⟩
  have hT₀not : T₀ ∉ Set.range g := by
    rintro ⟨⟨x, hxS⟩, h⟩
    have heq : insert x S.1 = S.1 \ {y} := congrArg Subtype.val h
    have hxmem : x ∈ S.1 \ {y} := heq ▸ Set.mem_insert x S.1
    exact hxS hxmem.1
  have hsub : insert T₀ (Set.range g) ⊆ (X.xtar G).neighborSet S := by
    refine Set.insert_subset hT₀mem ?_
    rintro _ ⟨⟨x, hxS⟩, rfl⟩
    exact X.xtar_adj_iff_insert.mpr (Or.inl ⟨x, hxS, rfl⟩)
  have hinj : Function.Injective g := fun ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ h ↦ by
    have hins : insert x₁ S.1 = insert x₂ S.1 := congrArg Subtype.val h
    have hx₁m : x₁ ∈ insert x₂ S.1 := hins ▸ Set.mem_insert x₁ S.1
    rcases hx₁m with rfl | hx₁S
    · rfl
    · exact (hx₁ hx₁S).elim
  have hc : Nat.card {x : V // x ∉ S.1} = S.1ᶜ.ncard := Nat.card_coe_set_eq S.1ᶜ
  have hcard : (insert T₀ (Set.range g)).ncard = Nat.card V - S.1.ncard + 1 := by
    rw [Set.ncard_insert_of_notMem hT₀not (Set.toFinite _),
      ← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ, hc]
    have hsum := Set.ncard_add_ncard_compl S.1
    omega
  exact hcard ▸ Set.ncard_le_ncard hsub (Set.toFinite _)

/-- Universal minimum degree bound: every vertex of `X.xtar G` has at least
`Nat.card V - X.upperXNumber G` neighbors. -/
theorem natCard_sub_upperXNumber_le_ncard_neighborSet_xtar [Finite V] (G : SimpleGraph V)
    (S : {A : Set V // X.IsXSet G A}) :
    Nat.card V - X.upperXNumber G ≤ ((X.xtar G).neighborSet S).ncard := by
  obtain ⟨M, hMsub, hMmin⟩ := X.exists_subset_isMinimalXSet S.2
  classical
  let f : {x : V // x ∉ M} → {A : Set V // X.IsXSet G A} := fun x ↦
    if hxS : x.1 ∈ S.1 then
      ⟨S.1 \ {x.1}, X.mono hMmin.isXSet (Set.subset_sdiff_singleton hMsub x.2)⟩
    else
      ⟨insert x.1 S.1, X.mono S.2 (Set.subset_insert x.1 S.1)⟩
  have hmem : Set.range f ⊆ (X.xtar G).neighborSet S := by
    rintro _ ⟨x, rfl⟩
    change (X.xtar G).Adj S (f x)
    dsimp [f]
    split_ifs with hxS
    · exact X.xtar_adj_iff_insert.mpr
        (Or.inr ⟨x.1, fun h ↦ h.2 rfl, insert_sdiff_self_of_mem hxS⟩)
    · exact X.xtar_adj_iff_insert.mpr (Or.inl ⟨x.1, hxS, rfl⟩)
  have hinj : Function.Injective f := by
    intro x₁ x₂ h
    have hval : (f x₁).1 = (f x₂).1 := congrArg Subtype.val h
    have hsd : symmDiff S.1 (f x₁).1 = symmDiff S.1 (f x₂).1 := by rw [hval]
    have hsd_eq : ∀ x : {z : V // z ∉ M}, symmDiff S.1 (f x).1 = {x.1} := fun x ↦ by
      dsimp [f]
      split_ifs with hxS
      · ext z; simp only [Set.mem_symmDiff, Set.mem_sdiff, Set.mem_singleton_iff]
        constructor
        · rintro (⟨hzS, hnot⟩ | ⟨⟨hzS, _⟩, hzS'⟩)
          · by_contra hzx; exact hnot ⟨hzS, hzx⟩
          · exact (hzS' hzS).elim
        · rintro rfl; exact Or.inl ⟨hxS, fun h ↦ h.2 rfl⟩
      · ext z; simp only [Set.mem_symmDiff, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro (⟨hzS, hnot⟩ | ⟨rfl | hzS, hzS'⟩)
          · exact (hnot (Or.inr hzS)).elim
          · rfl
          · exact (hzS' hzS).elim
        · rintro rfl; exact Or.inr ⟨Or.inl rfl, hxS⟩
    rw [hsd_eq x₁, hsd_eq x₂] at hsd
    exact Subtype.ext (Set.singleton_eq_singleton_iff.mp hsd)
  have hc : Nat.card {x : V // x ∉ M} = Mᶜ.ncard := Nat.card_coe_set_eq Mᶜ
  have hcard : (Set.range f).ncard = Nat.card V - M.ncard := by
    rw [← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ, hc]
    have hsum := Set.ncard_add_ncard_compl M
    omega
  have hMle := X.ncard_le_upperXNumber hMmin
  exact (by omega : Nat.card V - X.upperXNumber G ≤ Nat.card V - M.ncard).trans
    (hcard ▸ Set.ncard_le_ncard hmem (Set.toFinite _))

/-- Observation `main.tex:213`: an $X$-set `S` on a finite graph has degree `Nat.card V` in
`X.xtarLe G (S.ncard + 1)` iff `S \ {x}` is an $X$-set for every `x ∈ S`. -/
theorem ncard_neighborSet_xtarLe_succ_eq_natCard_iff [Finite V] {G : SimpleGraph V}
    {S : Set V} (hS : X.IsXSet G S) :
    let uS : {A : Set V // X.IsXSet G A ∧ A.ncard ≤ S.ncard + 1} := ⟨S, hS, Nat.le_succ _⟩
    ((X.xtarLe G (S.ncard + 1)).neighborSet uS).ncard = Nat.card V ↔
      ∀ x ∈ S, X.IsXSet G (S \ {x}) := by
  intro uS
  have huS : uS.1 = S := rfl
  classical
  let e := X.xtarLeEmbedding G (S.ncard + 1)
  have hsub_deg : ∀ x ∈ S, ∀ hxX : X.IsXSet G (S \ {x}),
      (⟨S \ {x}, hxX, (Set.ncard_sdiff_singleton_le S x).trans (Nat.le_succ _)⟩ :
        {A : Set V // X.IsXSet G A ∧ A.ncard ≤ S.ncard + 1}) ∈
          (X.xtarLe G (S.ncard + 1)).neighborSet uS := fun x hxS _ ↦
    X.xtarLe_adj_iff_insert.mpr (Or.inr ⟨x, fun h ↦ h.2 rfl, insert_sdiff_self_of_mem hxS⟩)
  refine ⟨fun hdeg x hxS ↦ ?_, fun hall ↦ ?_⟩
  · by_contra hxnot
    have hex_z : ∀ T : {T // T ∈ (X.xtarLe G (S.ncard + 1)).neighborSet uS},
        ∃ z : V, symmDiff S T.1.1 = {z} :=
      fun T ↦ Set.encard_eq_one.mp (X.xtarLe_adj.mp T.2)
    let zOf : {T // T ∈ (X.xtarLe G (S.ncard + 1)).neighborSet uS} → V :=
      fun T ↦ Classical.choose (hex_z T)
    let f : {T // T ∈ (X.xtarLe G (S.ncard + 1)).neighborSet uS} → {z : V // z ≠ x} :=
      fun T ↦ ⟨zOf T, fun hzx ↦ by
        have hz : symmDiff S T.1.1 = {zOf T} := Classical.choose_spec (hex_z T)
        rw [hzx] at hz
        rcases (X.xtarLe_adj_iff_insert.mp T.2) with ⟨y, hyS, hTy⟩ | ⟨y, hyT, hSy⟩
        · rw [huS] at hyS hTy
          have hxy : y ∈ symmDiff S T.1.1 := by
            rw [hTy]; exact Set.mem_symmDiff.mpr (Or.inr ⟨Set.mem_insert y S, hyS⟩)
          rw [hz, Set.mem_singleton_iff] at hxy
          exact hyS (hxy ▸ hxS)
        · rw [huS] at hSy
          have hxy : y ∈ symmDiff S T.1.1 :=
            Set.mem_symmDiff.mpr (Or.inl ⟨hSy ▸ Set.mem_insert y T.1.1, hyT⟩)
          rw [hz, Set.mem_singleton_iff] at hxy
          subst hxy
          have hTdiff : T.1.1 = S \ {y} := by
            ext w
            simp only [Set.mem_sdiff, Set.mem_singleton_iff]
            refine ⟨fun hw ↦ ⟨hSy ▸ Set.mem_insert_of_mem y hw, fun hwy ↦ hyT (hwy ▸ hw)⟩,
              fun ⟨hwS, hwy⟩ ↦ ?_⟩
            rcases (hSy ▸ hwS : w ∈ insert y T.1.1) with rfl | hwT
            · exact (hwy rfl).elim
            · exact hwT
          exact hxnot (hTdiff ▸ T.1.2.1)⟩
    have hinj : Function.Injective f := by
      intro T₁ T₂ h
      have h₁ : symmDiff S T₁.1.1 = {zOf T₁} := Classical.choose_spec (hex_z T₁)
      have h₂ : symmDiff S T₂.1.1 = {zOf T₂} := Classical.choose_spec (hex_z T₂)
      have hzv : zOf T₁ = zOf T₂ := congrArg Subtype.val h
      have hsd : symmDiff S T₁.1.1 = symmDiff S T₂.1.1 := by rw [h₁, h₂, hzv]
      exact Subtype.ext (Subtype.ext (eq_of_symmDiff_eq S T₁.1.1 T₂.1.1 hsd))
    have hle : ((X.xtarLe G (S.ncard + 1)).neighborSet uS).ncard ≤ Nat.card {z : V // z ≠ x} := by
      rw [← Nat.card_coe_set_eq]
      exact Nat.card_le_card_of_injective f hinj
    have hlt : Nat.card {z : V // z ≠ x} < Nat.card V := by
      have : Nonempty V := ⟨x⟩
      have hc : Nat.card {z : V // z ≠ x} = ({x}ᶜ : Set V).ncard :=
        Nat.card_coe_set_eq ({x}ᶜ : Set V)
      have hsum := Set.ncard_add_ncard_compl ({x} : Set V)
      rw [Set.ncard_singleton] at hsum
      omega
    omega
  · apply le_antisymm
    · have himg : e '' (X.xtarLe G (S.ncard + 1)).neighborSet uS ⊆
          (X.xtar G).neighborSet (e uS) :=
        fun _ ⟨T, hT, hTe⟩ ↦ hTe ▸ (e.map_adj_iff (v := uS) (w := T)).mpr hT
      exact (Set.ncard_image_of_injective _ e.injective ▸
        Set.ncard_le_ncard himg (Set.toFinite _)).trans
          (X.ncard_neighborSet_xtar_le_natCard G _)
    · let g : V → {A : Set V // X.IsXSet G A ∧ A.ncard ≤ S.ncard + 1} := fun x ↦
        if hxS : x ∈ S then
          ⟨S \ {x}, hall x hxS, (Set.ncard_sdiff_singleton_le S x).trans (Nat.le_succ _)⟩
        else
          ⟨insert x S, X.mono hS (Set.subset_insert x S), by
            rw [Set.ncard_insert_of_notMem hxS (Set.toFinite S)]⟩
      have hmem : Set.range g ⊆ (X.xtarLe G (S.ncard + 1)).neighborSet uS := by
        rintro _ ⟨x, rfl⟩
        dsimp [g]
        split_ifs with hxS
        · exact hsub_deg x hxS (hall x hxS)
        · exact X.xtarLe_adj_iff_insert.mpr (Or.inl ⟨x, hxS, rfl⟩)
      have hinj : Function.Injective g := by
        intro x₁ x₂ h
        have hsd_eq : ∀ x : V, symmDiff S (g x).1 = {x} := fun x ↦ by
          dsimp [g]
          split_ifs with hxS
          · ext z; simp only [Set.mem_symmDiff, Set.mem_sdiff, Set.mem_singleton_iff]
            constructor
            · rintro (⟨hz, hn⟩ | ⟨⟨hz, _⟩, hn⟩)
              · by_contra hzx; exact hn ⟨hz, hzx⟩
              · exact (hn hz).elim
            · rintro rfl
              exact Or.inl ⟨hxS, fun h' ↦ h'.2 rfl⟩
          · ext z; simp only [Set.mem_symmDiff, Set.mem_insert_iff, Set.mem_singleton_iff]
            constructor
            · rintro (⟨hz, hn⟩ | ⟨rfl | hz, hn⟩)
              · exact (hn (Or.inr hz)).elim
              · rfl
              · exact (hn hz).elim
            · rintro rfl
              exact Or.inr ⟨Or.inl rfl, hxS⟩
        have hsd : symmDiff S (g x₁).1 = symmDiff S (g x₂).1 := by rw [congrArg Subtype.val h]
        rw [hsd_eq x₁, hsd_eq x₂] at hsd
        exact Set.singleton_eq_singleton_iff.mp hsd
      have hcard : (Set.range g).ncard = Nat.card V := by
        rw [← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ]
      exact hcard ▸ Set.ncard_le_ncard hmem (Set.toFinite _)

/-- Universal upper bound $x_0(G) \le \overline{X}(G) + X(G)$ (`Theorem 1.7(3)`). -/
theorem xConnNumber_le_upperXNumber_add_xNumber [Finite V] (G : SimpleGraph V) :
    X.xConnNumber G ≤ X.upperXNumber G + X.xNumber G := by
  obtain ⟨B₀, hB₀, hB₀card⟩ := X.exists_isXSet_ncard_eq G
  rcases isEmpty_or_nonempty V with hE | hNE
  · have : Nat.card V = 0 := @Nat.card_of_isEmpty V hE
    exact (X.xConnNumber_le_natCard G).trans (by omega)
  · have hpos : 1 ≤ X.xNumber G := X.one_le_xNumber G
    let k := X.upperXNumber G + X.xNumber G
    have hklt : X.upperXNumber G < k := by omega
    suffices hconn : (X.xtarLe G k).Connected from
      (X.connected_xtarLe_of_connected_of_upperXNumber_lt hklt hconn).2
    let uB₀ : {A : Set V // X.IsXSet G A ∧ A.ncard ≤ k} := ⟨B₀, hB₀, by omega⟩
    have : Nonempty {A : Set V // X.IsXSet G A ∧ A.ncard ≤ k} := ⟨uB₀⟩
    have hreachB₀ : ∀ S : {A : Set V // X.IsXSet G A ∧ A.ncard ≤ k},
        (X.xtarLe G k).Reachable S uB₀ := fun S ↦ by
      obtain ⟨M, hMsub, hMmin⟩ := X.exists_subset_isMinimalXSet S.2.1
      have hMk : M.ncard ≤ k := (X.ncard_le_upperXNumber hMmin).trans (by omega)
      let uM : {A : Set V // X.IsXSet G A ∧ A.ncard ≤ k} := ⟨M, hMmin.isXSet, hMk⟩
      have hMB₀_card : (M ∪ B₀).ncard ≤ k := by
        have hle := Set.ncard_union_le M B₀
        have hMbar := X.ncard_le_upperXNumber hMmin
        omega
      let uU : {A : Set V // X.IsXSet G A ∧ A.ncard ≤ k} :=
        ⟨M ∪ B₀, X.mono hMmin.isXSet Set.subset_union_left, hMB₀_card⟩
      have r₁ : (X.xtarLe G k).Reachable uM S := X.reachable_xtarLe_of_subset hMsub
      have r₂ : (X.xtarLe G k).Reachable uM uU := X.reachable_xtarLe_of_subset Set.subset_union_left
      have r₃ : (X.xtarLe G k).Reachable uB₀ uU :=
        X.reachable_xtarLe_of_subset Set.subset_union_right
      exact r₁.symm.trans (r₂.trans r₃.symm)
    exact ⟨fun S₁ S₂ ↦ (hreachB₀ S₁).trans (hreachB₀ S₂).symm⟩

/-- Induced hypercube embedding `X.xtar G ↪g indexedHypercubeGraph V`. -/
noncomputable def xtarHypercubeEmbedding (G : SimpleGraph V) :
    X.xtar G ↪g indexedHypercubeGraph V where
  toFun S v := by classical exact decide (v ∈ S.1)
  inj' S₁ S₂ h := by
    classical
    ext v
    have hv := congrFun h v
    simpa using hv
  map_rel_iff' {S₁ S₂} := by
    classical
    change (indexedHypercubeGraph V).Adj (fun v ↦ decide (v ∈ S₁.1)) (fun v ↦ decide (v ∈ S₂.1)) ↔
      (X.xtar G).Adj S₁ S₂
    rw [indexedHypercubeGraph_adj, X.xtar_adj_iff_exists_singleton]
    refine ⟨fun ⟨v, hne, hall⟩ ↦ ⟨v, Set.ext fun w ↦ ?_⟩, fun ⟨v, hv⟩ ↦ ⟨v, ?_, fun w hw ↦ ?_⟩⟩
    · simp only [Set.mem_symmDiff, Set.mem_singleton_iff]
      by_cases hwv : w = v
      · subst hwv
        refine ⟨fun _ ↦ rfl, fun _ ↦ ?_⟩
        by_cases hm₁ : w ∈ S₁.1 <;> by_cases hm₂ : w ∈ S₂.1 <;> simp [hm₁, hm₂] at hne ⊢
      · refine ⟨fun h ↦ (hwv ?_).elim, fun h ↦ (hwv h).elim⟩
        have heq := hall w hwv
        rcases h with ⟨h1, h2⟩ | ⟨h2, h1⟩ <;> simp [h1, h2] at heq
    · have hmem : v ∈ symmDiff S₁.1 S₂.1 := hv ▸ Set.mem_singleton v
      rcases Set.mem_symmDiff.mp hmem with ⟨h1, h2⟩ | ⟨h2, h1⟩
      · intro heq; simp [h1, h2] at heq
      · intro heq; simp [h1, h2] at heq
    · have hnot : w ∉ symmDiff S₁.1 S₂.1 := by rw [hv]; exact hw
      by_cases hm₁ : w ∈ S₁.1 <;> by_cases hm₂ : w ∈ S₂.1
      · simp only [hm₁, hm₂]
      · exact (hnot (Set.mem_symmDiff.mpr (Or.inl ⟨hm₁, hm₂⟩))).elim
      · exact (hnot (Set.mem_symmDiff.mpr (Or.inr ⟨hm₂, hm₁⟩))).elim
      · simp only [hm₁, hm₂]

/-- Induced hypercube embedding `X.xtarLe G k ↪g hypercubeGraph n` when `Nat.card V = n`
(`Theorem 1.7(5)`). -/
noncomputable def xtarLeHypercubeEmbedding [Finite V] (G : SimpleGraph V) (k : ℕ)
    {n : ℕ} (hn : Nat.card V = n) : X.xtarLe G k ↪g hypercubeGraph n := by
  have eV : V ≃ Fin n := hn ▸ Finite.equivFin V
  let eQ : indexedHypercubeGraph V ≃g hypercubeGraph n :=
    hammingGraphCongr eV (Equiv.refl Bool)
  exact (X.xtarLeEmbedding G k).trans ((X.xtarHypercubeEmbedding G).trans eQ.toEmbedding)

/-- Every `X.xtarLe G k` is bipartite (`Theorem 1.7(5)`). -/
theorem isBipartite_xtarLe [Finite V] (G : SimpleGraph V) (k : ℕ) :
    (X.xtarLe G k).IsBipartite := by
  obtain ⟨f⟩ := isBipartite_hypercubeGraph (Nat.card V)
  exact ⟨f.comp (X.xtarLeHypercubeEmbedding G k rfl).toHom⟩

/-- Every `X.xtar G` is bipartite. -/
theorem isBipartite_xtar [Finite V] (G : SimpleGraph V) : (X.xtar G).IsBipartite := by
  obtain ⟨f⟩ := X.isBipartite_xtarLe G (Nat.card V)
  exact ⟨f.comp (X.xtarLeIsoXtarOfNatCardLe G le_rfl).symm.toHom⟩

/-- **Theorem 1.7(6)** (`main.tex:319`): for any finite nonempty graph `G` with no isolated
vertices, `X.xtar G` is never isomorphic to any hypercube `hypercubeGraph t`. -/
theorem isEmpty_xtar_iso_hypercubeGraph [Finite V] [Nonempty V] {G : SimpleGraph V}
    (hiso : ∀ v : V, ¬ G.IsIsolated v) (t : ℕ) :
    IsEmpty (X.xtar G ≃g hypercubeGraph t) := by
  refine ⟨fun e ↦ ?_⟩
  let uU : {A : Set V // X.IsXSet G A} := ⟨Set.univ, X.isXSet_univ G⟩
  have hdegU : ((X.xtar G).neighborSet uU).ncard = Nat.card V :=
    X.ncard_neighborSet_xtar_univ hiso
  have hdegQ : ((hypercubeGraph t).neighborSet (e uU)).ncard = t := by
    rw [(hypercubeGraph t).ncard_neighborSet (e uU)]
    exact (isRegularOfDegree_hypercubeGraph t).degree_eq (e uU)
  have hdeg_eq : ((X.xtar G).neighborSet uU).ncard =
      ((hypercubeGraph t).neighborSet (e uU)).ncard := by
    have himg : e '' (X.xtar G).neighborSet uU = (hypercubeGraph t).neighborSet (e uU) := by
      ext y; obtain ⟨x, rfl⟩ := e.surjective y
      simp only [e.injective.mem_set_image, mem_neighborSet]
      exact e.map_adj_iff.symm
    rw [← himg, Set.ncard_image_of_injective _ e.injective]
  have hnt : Nat.card V = t := hdegU.symm.trans (hdeg_eq.trans hdegQ)
  have hpow_fin : ∀ m : ℕ, Nat.card (Fin m → Bool) = 2 ^ m := fun m ↦ by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hcard_xtar : Nat.card {A : Set V // X.IsXSet G A} = 2 ^ Nat.card V := by
    rw [Nat.card_congr e.toEquiv, hnt, hpow_fin t]
  let j : {A : Set V // X.IsXSet G A} → {A : Set V // A ≠ ∅} :=
    fun S ↦ ⟨S.1, fun h0 ↦ X.not_isXSet_empty G (h0 ▸ S.2)⟩
  have hj : Function.Injective j := fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
  have hle : Nat.card {A : Set V // X.IsXSet G A} ≤ Nat.card {A : Set V // A ≠ ∅} :=
    Nat.card_le_card_of_injective j hj
  have hpow : Nat.card (Set V) = 2 ^ Nat.card V := by
    have eV : V ≃ Fin (Nat.card V) := Finite.equivFin V
    let eSet : Set V ≃ (Fin (Nat.card V) → Bool) :=
      { toFun := fun A i ↦ by classical exact decide (eV.symm i ∈ A)
        invFun := fun f ↦ {v | f (eV v) = true}
        left_inv := fun A ↦ by classical ext v; simp
        right_inv := fun f ↦ by
          classical
          funext i
          cases hi : f i <;> simp [hi] }
    rw [Nat.card_congr eSet, hpow_fin]
  have hne_card : Nat.card {A : Set V // A ≠ ∅} + 1 = Nat.card (Set V) := by
    have hc : Nat.card {A : Set V // A ≠ ∅} = ({∅}ᶜ : Set (Set V)).ncard :=
      Nat.card_coe_set_eq ({∅}ᶜ : Set (Set V))
    have hsum := Set.ncard_add_ncard_compl ({∅} : Set (Set V))
    rw [Set.ncard_singleton] at hsum
    omega
  omega

/-- Isomorphic `X.xtar` graphs on isolate-free finite graphs have equal base orders and
equal upper $X$-numbers (`Corollary 1.9(1),(3)`). -/
theorem natCard_and_upperXNumber_eq_of_xtar_iso [Finite V] [Finite W]
    {G : SimpleGraph V} {G' : SimpleGraph W}
    (hG : ∀ v : V, ¬ G.IsIsolated v) (hG' : ∀ w : W, ¬ G'.IsIsolated w)
    (e : X.xtar G ≃g X.xtar G') :
    Nat.card V = Nat.card W ∧ X.upperXNumber G = X.upperXNumber G' := by
  have hdeg_eq : ∀ S : {A : Set V // X.IsXSet G A},
      ((X.xtar G).neighborSet S).ncard = ((X.xtar G').neighborSet (e S)).ncard := fun S ↦ by
    have himg : e '' (X.xtar G).neighborSet S = (X.xtar G').neighborSet (e S) := by
      ext y; obtain ⟨x, rfl⟩ := e.surjective y
      simp only [e.injective.mem_set_image, mem_neighborSet]
      exact e.map_adj_iff.symm
    rw [← himg, Set.ncard_image_of_injective _ e.injective]
  have hn_le : Nat.card V ≤ Nat.card W := by
    let uU : {A : Set V // X.IsXSet G A} := ⟨Set.univ, X.isXSet_univ G⟩
    rw [← X.ncard_neighborSet_xtar_univ hG, hdeg_eq uU]
    exact X.ncard_neighborSet_xtar_le_natCard G' (e uU)
  have hn_ge : Nat.card W ≤ Nat.card V := by
    let uU' : {A : Set W // X.IsXSet G' A} := ⟨Set.univ, X.isXSet_univ G'⟩
    have hU' : ((X.xtar G').neighborSet uU').ncard = Nat.card W :=
      X.ncard_neighborSet_xtar_univ hG'
    have heU' : e (e.symm uU') = uU' := e.apply_symm_apply uU'
    rw [← hU', ← heU', ← hdeg_eq (e.symm uU')]
    exact X.ncard_neighborSet_xtar_le_natCard G (e.symm uU')
  have hn : Nat.card V = Nat.card W := le_antisymm hn_le hn_ge
  refine ⟨hn, le_antisymm ?_ ?_⟩
  · obtain ⟨M, hMmin, hMcard⟩ := X.exists_isMinimalXSet_ncard_eq G
    let uM : {A : Set V // X.IsXSet G A} := ⟨M, hMmin.isXSet⟩
    have hd₁ : ((X.xtar G).neighborSet uM).ncard = Nat.card V - X.upperXNumber G := by
      rw [X.ncard_neighborSet_xtar_of_isMinimalXSet hMmin, hMcard]
    have hd₂ := X.natCard_sub_upperXNumber_le_ncard_neighborSet_xtar G' (e uM)
    have hbar₁ := X.upperXNumber_le_natCard G
    have hbar₂ := X.upperXNumber_le_natCard G'
    rw [hdeg_eq uM] at hd₁
    omega
  · obtain ⟨M', hM'min, hM'card⟩ := X.exists_isMinimalXSet_ncard_eq G'
    let uM' : {A : Set W // X.IsXSet G' A} := ⟨M', hM'min.isXSet⟩
    have hd₁ : ((X.xtar G').neighborSet uM').ncard = Nat.card W - X.upperXNumber G' := by
      rw [X.ncard_neighborSet_xtar_of_isMinimalXSet hM'min, hM'card]
    have hd₂ := X.natCard_sub_upperXNumber_le_ncard_neighborSet_xtar G (e.symm uM')
    have hbar₁ := X.upperXNumber_le_natCard G
    have hbar₂ := X.upperXNumber_le_natCard G'
    have heM' : e (e.symm uM') = uM' := e.apply_symm_apply uM'
    rw [← heM', ← hdeg_eq (e.symm uM')] at hd₁
    omega

end XSetParam

/-- **Theorem 1.7(1)** (`\label{t:univ-z1}`, `main.tex:309–310`):
$\Delta(\mathscr{Z}^{\mathrm{TAR}}(G)) = n$ for a finite isolate-free graph of order `n`. -/
theorem maxDegree_ztar {V : Type u} [Finite V] {G : SimpleGraph V}
    (hiso : ∀ v : V, ¬ G.IsIsolated v)
    [Fintype {S : Set V // G.IsZeroForcingSet S}] [DecidableRel (ztar G).Adj] :
    (ztar G).maxDegree = Nat.card V := by
  apply le_antisymm
  · refine (ztar G).maxDegree_le_of_forall_degree_le (Nat.card V) fun S ↦ ?_
    rw [← (ztar G).ncard_neighborSet S]
    exact zeroForcingParam.ncard_neighborSet_xtar_le_natCard G S
  · let uU : {S : Set V // G.IsZeroForcingSet S} := ⟨Set.univ, G.isZeroForcingSet_univ⟩
    have hdeg : (ztar G).degree uU = Nat.card V := by
      rw [← (ztar G).ncard_neighborSet uU]
      exact zeroForcingParam.ncard_neighborSet_xtar_univ hiso
    exact hdeg ▸ (ztar G).degree_le_maxDegree uU

/-- **Theorem 1.7(2)** (`\label{t:univ-z1}`, `main.tex:311–312`):
$\delta(\mathscr{Z}^{\mathrm{TAR}}(G)) = n - \overline{Z}(G)$ for any finite graph `G` of order
`n`. -/
theorem minDegree_ztar {V : Type u} [Finite V] (G : SimpleGraph V)
    [Fintype {S : Set V // G.IsZeroForcingSet S}] [DecidableRel (ztar G).Adj] :
    (ztar G).minDegree = Nat.card V - G.upperZeroForcingNumber := by
  have : Nonempty {S : Set V // G.IsZeroForcingSet S} := ⟨⟨Set.univ, G.isZeroForcingSet_univ⟩⟩
  apply le_antisymm
  · obtain ⟨M, hMmin, hMcard⟩ := G.exists_isMinimalZeroForcingSet_ncard_eq
    let uM : {S : Set V // G.IsZeroForcingSet S} := ⟨M, hMmin.1⟩
    have huM : uM.1 = M := rfl
    have hdeg : (ztar G).degree uM = Nat.card V - G.upperZeroForcingNumber := by
      rw [← (ztar G).ncard_neighborSet uM]
      exact (zeroForcingParam.ncard_neighborSet_xtar_of_isMinimalXSet (S := uM)
        ((zeroForcingParam_isMinimalXSet G M).mpr hMmin)).trans (by rw [huM, hMcard])
    exact hdeg ▸ (ztar G).minDegree_le_degree uM
  · refine (ztar G).le_minDegree_of_forall_le_degree _ fun S ↦ ?_
    rw [← (ztar G).ncard_neighborSet S, ← zeroForcingParam_upperXNumber]
    exact zeroForcingParam.natCard_sub_upperXNumber_le_ncard_neighborSet_xtar G S

/-- On a finite nonempty graph with no isolated vertices, if `M` is a minimal zero forcing set of
cardinality `k`, then `M` is isolated in `ztarLe G k` while `G` has another zero forcing set of
cardinality `≤ k`, so `ztarLe G k` is disconnected (`main.tex:230–231`). -/
theorem not_connected_ztarLe_of_exists_isMinimalZeroForcingSet {V : Type u} [Finite V] [Nonempty V]
    {G : SimpleGraph V} (hiso : ∀ v : V, ¬ G.IsIsolated v) {k : ℕ} {M : Set V}
    (hMmin : G.IsMinimalZeroForcingSet M) (hMcard : M.ncard = k) :
    ¬ (ztarLe G k).Connected := by
  intro hconn
  obtain ⟨B₁, B₂, hne12, hB₁, hB₂⟩ := exists_ne_isMinimumZeroForcingSet hiso
  obtain ⟨hB₁zf, hB₁c⟩ := isMinimumZeroForcingSet_iff_ncard_eq.mp hB₁
  obtain ⟨hB₂zf, hB₂c⟩ := isMinimumZeroForcingSet_iff_ncard_eq.mp hB₂
  have hZk : G.zeroForcingNumber ≤ k :=
    hMcard ▸ G.zeroForcingNumber_le_of_isZeroForcingSet hMmin.1
  obtain ⟨B, hBzf, hBk, hMB⟩ : ∃ B : Set V, G.IsZeroForcingSet B ∧ B.ncard ≤ k ∧ M ≠ B := by
    by_cases hMB₁ : M = B₁
    · exact ⟨B₂, hB₂zf, hB₂c.le.trans hZk, hMB₁ ▸ hne12⟩
    · exact ⟨B₁, hB₁zf, hB₁c.le.trans hZk, hMB₁⟩
  let uM : {S : Set V // G.IsZeroForcingSet S ∧ S.ncard ≤ k} := ⟨M, hMmin.1, hMcard.le⟩
  let uB : {S : Set V // G.IsZeroForcingSet S ∧ S.ncard ≤ k} := ⟨B, hBzf, hBk⟩
  have hne_u : uM ≠ uB := fun h ↦ hMB (congrArg Subtype.val h)
  obtain ⟨p⟩ := hconn uM uB
  generalize hv : uB = v at p
  cases p with
  | nil => exact hne_u hv.symm
  | @cons _ w _ hadj _ =>
    rcases zeroForcingParam.xtarLe_adj_iff_insert.mp hadj with ⟨x, hxM, hw⟩ | ⟨x, hxw, hMeq⟩
    · have hcw : w.1.ncard = k + 1 := by
        rw [hw, Set.ncard_insert_of_notMem hxM (Set.toFinite M), hMcard]
      exact absurd w.2.2 (by omega)
    · change M = insert x w.1 at hMeq
      have hss : w.1 ⊂ M := by
        rw [hMeq]
        exact ⟨Set.subset_insert x w.1, fun h ↦ hxw (h (Set.mem_insert x w.1))⟩
      exact hMmin.2 w.1 hss w.2.1

/-- On a finite nonempty graph with no isolated vertices, `ztarLe G G.zeroForcingNumber`
($\mathscr{Z}_{Z(G)}^{\mathrm{TAR}}(G)$) is disconnected (`main.tex:231`). -/
theorem not_connected_ztarLe_zeroForcingNumber {V : Type u} [Finite V] [Nonempty V]
    {G : SimpleGraph V} (hiso : ∀ v : V, ¬ G.IsIsolated v) :
    ¬ (ztarLe G G.zeroForcingNumber).Connected := by
  obtain ⟨B, hB⟩ := G.exists_isMinimumZeroForcingSet
  exact not_connected_ztarLe_of_exists_isMinimalZeroForcingSet hiso
    hB.isMinimalZeroForcingSet (isMinimumZeroForcingSet_iff_ncard_eq.mp hB).2

/-- On a finite nonempty graph with no isolated vertices, `ztarLe G G.upperZeroForcingNumber`
($\mathscr{Z}_{\overline{Z}(G)}^{\mathrm{TAR}}(G)$) is disconnected (`main.tex:231`). -/
theorem not_connected_ztarLe_upperZeroForcingNumber {V : Type u} [Finite V] [Nonempty V]
    {G : SimpleGraph V} (hiso : ∀ v : V, ¬ G.IsIsolated v) :
    ¬ (ztarLe G G.upperZeroForcingNumber).Connected := by
  obtain ⟨M, hMmin, hMcard⟩ := G.exists_isMinimalZeroForcingSet_ncard_eq
  exact not_connected_ztarLe_of_exists_isMinimalZeroForcingSet hiso hMmin hMcard

/-- **Theorem 1.7(3)** (`\label{t:univ-z1}`, `main.tex:313–314`):
$\overline{Z}(G) + 1 \le z_0(G) \le \min\{\overline{Z}(G) + Z(G), n\}$ on any finite nonempty
graph with no isolated vertices. -/
theorem zConnNumber_bounds {V : Type u} [Finite V] [Nonempty V] {G : SimpleGraph V}
    (hiso : ∀ v : V, ¬ G.IsIsolated v) :
    G.upperZeroForcingNumber + 1 ≤ zConnNumber G ∧
      zConnNumber G ≤ min (G.upperZeroForcingNumber + G.zeroForcingNumber) (Nat.card V) := by
  refine ⟨?_, le_min ?_ (zeroForcingParam.xConnNumber_le_natCard G)⟩
  · simpa [zConnNumber_def] using zeroForcingParam.upperXNumber_add_one_le_xConnNumber hiso
  · simpa [zConnNumber_def] using zeroForcingParam.xConnNumber_le_upperXNumber_add_xNumber G

/-- **Theorem 1.7(4)** (`\label{t:univ-z1}`, `main.tex:315–316`):
if $Z(G) = 1$ on an isolate-free finite nonempty graph, then $z_0(G) = \overline{Z}(G) + 1$. -/
theorem zConnNumber_eq_of_zeroForcingNumber_eq_one {V : Type u} [Finite V] [Nonempty V]
    {G : SimpleGraph V} (hiso : ∀ v : V, ¬ G.IsIsolated v) (hZ : G.zeroForcingNumber = 1) :
    zConnNumber G = G.upperZeroForcingNumber + 1 := by
  obtain ⟨hlo, hhi⟩ := zConnNumber_bounds hiso
  have hle : zConnNumber G ≤ G.upperZeroForcingNumber + G.zeroForcingNumber :=
    hhi.trans (min_le_left _ _)
  omega

/-- **Theorem 1.7(5)** (`\label{t:univ-z1}`, `main.tex:317–318`):
for every `k`, `ztarLe G k` embeds into `hypercubeGraph n` (`n = Nat.card V`) and is bipartite. -/
theorem ztarLe_subgraph_hypercube_and_isBipartite {V : Type u} [Finite V] (G : SimpleGraph V)
    (k : ℕ) :
    Nonempty (ztarLe G k ↪g hypercubeGraph (Nat.card V)) ∧ (ztarLe G k).IsBipartite :=
  ⟨⟨zeroForcingParam.xtarLeHypercubeEmbedding G k rfl⟩,
    zeroForcingParam.isBipartite_xtarLe G k⟩

/-- **Theorem 1.7(6)** (`\label{t:univ-z1}`, `main.tex:319–320`):
no zero forcing TAR graph of an isolate-free finite nonempty graph is isomorphic to a hypercube. -/
theorem isEmpty_ztar_iso_hypercubeGraph {V : Type u} [Finite V] [Nonempty V] {G : SimpleGraph V}
    (hiso : ∀ v : V, ¬ G.IsIsolated v) (t : ℕ) :
    IsEmpty (ztar G ≃g hypercubeGraph t) :=
  zeroForcingParam.isEmpty_xtar_iso_hypercubeGraph hiso t

/-- **Corollary 1.8** (`\label{no-ZTAR=K2}`, `main.tex:324–325`):
there does not exist any finite graph `G` (even with isolated vertices) such that
$\mathscr{Z}^{\mathrm{TAR}}(G) \cong K_2$. -/
theorem isEmpty_ztar_iso_completeGraph_fin_two {V : Type u} [Finite V] (G : SimpleGraph V) :
    IsEmpty (ztar G ≃g completeGraph (Fin 2)) := by
  refine ⟨fun e ↦ ?_⟩
  have hcard2 : Nat.card {S : Set V // G.IsZeroForcingSet S} = 2 := by
    rw [Nat.card_congr e.toEquiv, Nat.card_fin]
  by_cases hall_iso : ∀ v : V, G.IsIsolated v
  · have hbot : G = ⊥ := by
      ext u v
      exact ⟨fun h ↦ (hall_iso u v h).elim, False.elim⟩
    subst hbot
    have huniq : ∀ S : {A : Set V // (⊥ : SimpleGraph V).IsZeroForcingSet A},
        S = ⟨Set.univ, (⊥ : SimpleGraph V).isZeroForcingSet_univ⟩ := fun S ↦
      Subtype.ext ((zeroForcingParam.isXSet_bot_iff S.1).mp S.2)
    let eUnit : {S : Set V // (⊥ : SimpleGraph V).IsZeroForcingSet S} ≃ Unit :=
      { toFun := fun _ ↦ ()
        invFun := fun _ ↦ ⟨Set.univ, (⊥ : SimpleGraph V).isZeroForcingSet_univ⟩
        left_inv := fun S ↦ (huniq S).symm
        right_inv := fun _ ↦ rfl }
    have hcard1 : Nat.card {S : Set V // (⊥ : SimpleGraph V).IsZeroForcingSet S} = 1 := by
      rw [Nat.card_congr eUnit]
      simp
    omega
  · have hex_v₁ : ∃ v₁ : V, ¬ G.IsIsolated v₁ := by
      by_contra hno
      exact hall_iso fun v ↦ by_contra fun hv ↦ hno ⟨v, hv⟩
    obtain ⟨v₁, hv₁⟩ := hex_v₁
    have hex : ∃ v₂ : V, G.Adj v₁ v₂ := by
      by_contra hno
      exact hv₁ fun w hw ↦ hno ⟨w, hw⟩
    obtain ⟨v₂, hv₁₂⟩ := hex
    have hv₂ : ¬ G.IsIsolated v₂ := fun h ↦ h v₁ hv₁₂.symm
    have hne12 : v₁ ≠ v₂ := G.ne_of_adj hv₁₂
    let S₀ : {S : Set V // G.IsZeroForcingSet S} := ⟨Set.univ, G.isZeroForcingSet_univ⟩
    let S₁ : {S : Set V // G.IsZeroForcingSet S} :=
      ⟨{v₁}ᶜ, zeroForcingParam.isXSet_compl_singleton_of_not_isIsolated hv₁⟩
    let S₂ : {S : Set V // G.IsZeroForcingSet S} :=
      ⟨{v₂}ᶜ, zeroForcingParam.isXSet_compl_singleton_of_not_isIsolated hv₂⟩
    have h01 : S₀ ≠ S₁ := fun h ↦ by
      have hv₁m : v₁ ∈ S₀.1 := Set.mem_univ v₁
      rw [congrArg Subtype.val h] at hv₁m
      exact hv₁m rfl
    have h02 : S₀ ≠ S₂ := fun h ↦ by
      have hv₂m : v₂ ∈ S₀.1 := Set.mem_univ v₂
      rw [congrArg Subtype.val h] at hv₂m
      exact hv₂m rfl
    have h12 : S₁ ≠ S₂ := fun h ↦ hne12 <|
      Set.singleton_eq_singleton_iff.mp (compl_injective (congrArg Subtype.val h))
    have h3 : 3 ≤ ({S₀, S₁, S₂} : Set {S : Set V // G.IsZeroForcingSet S}).ncard := by
      rw [Set.ncard_insert_of_notMem (by simp [h01, h02]) (Set.toFinite _),
        Set.ncard_pair h12]
    have hle2 : ({S₀, S₁, S₂} : Set {S : Set V // G.IsZeroForcingSet S}).ncard ≤ 2 := by
      have hle := Set.ncard_le_ncard (Set.subset_univ ({S₀, S₁, S₂} : Set _)) (Set.toFinite _)
      rwa [Set.ncard_univ, hcard2] at hle
    omega

end UniversalTarProperties

end Papers.arxiv_2205_09668
