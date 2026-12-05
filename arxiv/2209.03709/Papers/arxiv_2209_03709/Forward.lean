module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lixiang Chen, Edwin R. van Dam, Changjiang
   Bu, "All eigenvalues of the power hypergraph and signed subgraphs of a graph",
   arXiv:2209.03709 (v2), https://arxiv.org/abs/2209.03709, DOI:
   https://doi.org/10.1016/j.laa.2023.07.012. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.PowerHypergraph
public import Papers.arxiv_2209_03709.SignedAdj

/-!
# Forward Spectral Map from Signed Subgraphs to Power Hypergraphs

This module formalizes the forward spectral construction for `k`-power hypergraphs (`k ≥ 3`)
from signed subgraphs (and induced signed subgraphs when `k = 3`) in `arXiv:2209.03709v2`.

## Main declarations

- **Symmetric endpoint products and eigenvector ansatz**:
  `Papers.arxiv_2209_03709.edgeEndProd`,
  `Papers.arxiv_2209_03709.edgeEndProd_def`,
  `Papers.arxiv_2209_03709.edgeEndProd_mk`,
  `Papers.arxiv_2209_03709.signedForwardVec`,
  `Papers.arxiv_2209_03709.signedForwardVec_def`,
  `Papers.arxiv_2209_03709.signedForwardVec_inl_of_mem`,
  `Papers.arxiv_2209_03709.signedForwardVec_inl_of_notMem`,
  `Papers.arxiv_2209_03709.signedForwardVec_inr_of_mem_eq`,
  `Papers.arxiv_2209_03709.signedForwardVec_inr_of_mem_ne`,
  `Papers.arxiv_2209_03709.signedForwardVec_inr_of_notMem`.
- **Forward eigenvector and eigenvalue theorems**:
  `Papers.arxiv_2209_03709.signedForwardVec_isEigenvector`,
  `Papers.arxiv_2209_03709.exists_signedForwardVec_isEigenvector`,
  `Papers.arxiv_2209_03709.isEigenvalue_powerHypergraph_of_signedSubgraph`.

## Source correspondence

Corresponds to Section 3.1, Lemma  (lines 216–259) of
`powergraphsignedR.tex` (`arXiv:2209.03709v2`):
- **Sign-flip reduction, `k`-th root choices, and odd-`k` remark (lines 218–225, 258)**:
  `Papers.arxiv_2209_03709.exists_signedForwardVec_isEigenvector`.
- **Ansatz construction (lines 226–234)**:
  `Papers.arxiv_2209_03709.signedForwardVec`,
  `Papers.arxiv_2209_03709.signedForwardVec_def`,
  `Papers.arxiv_2209_03709.signedForwardVec_inl_of_mem`,
  `Papers.arxiv_2209_03709.signedForwardVec_inl_of_notMem`,
  `Papers.arxiv_2209_03709.signedForwardVec_inr_of_mem_eq`,
  `Papers.arxiv_2209_03709.signedForwardVec_inr_of_mem_ne`,
  `Papers.arxiv_2209_03709.signedForwardVec_inr_of_notMem`.
- **Forward eigenpair and eigenvalue theorems via `\eqref{shizi1}` and `\eqref{shizi2}`
  (lines 237–255)**:
  `Papers.arxiv_2209_03709.signedForwardVec_isEigenvector`,
  `Papers.arxiv_2209_03709.isEigenvalue_powerHypergraph_of_signedSubgraph`.

## Formalization notes

None.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2209_03709

open SimpleGraph

section ForwardAnsatz

/-- Symmetric product of vertex weights at the two endpoints of an unordered pair `e : Sym2 W`. -/
def edgeEndProd {W : Type*} (u : W → ℂ) (e : Sym2 W) : ℂ :=
  Sym2.lift ⟨fun a c ↦ u a * u c, fun _ _ ↦ mul_comm _ _⟩ e

/-- Definitional expansion of `edgeEndProd`. -/
theorem edgeEndProd_def {W : Type*} (u : W → ℂ) (e : Sym2 W) :
    edgeEndProd u e = Sym2.lift ⟨fun a c ↦ u a * u c, fun _ _ ↦ mul_comm _ _⟩ e := rfl

@[simp, grind =]
theorem edgeEndProd_mk {W : Type*} (u : W → ℂ) (a c : W) :
    edgeEndProd u s(a, c) = u a * u c := rfl

/-- Complex eigenvector ansatz on `G.powerHypergraph k` lifting an eigenpair `(β, y)` of a signed
subgraph `(H, π)` via `γ ^ 2 = lam`, `γ ^ k = β`, `z i ^ k = y i`, and `πk eH ^ k = π eH`. -/
noncomputable def signedForwardVec {V : Type*} {G : SimpleGraph V} {H : G.Subgraph}
    (k : ℕ) (v₀ : H.coe.edgeSet → Fin (k - 2)) (γ : ℂ)
    (z : H.verts → ℂ) (πk : H.coe.edgeSet → ℂ) :
    (V ⊕ (G.edgeSet × Fin (k - 2))) → ℂ := fun v ↦ by
  classical
  exact match v with
  | Sum.inl i => if hi : i ∈ H.verts then z ⟨i, hi⟩ ^ 2 else 0
  | Sum.inr (eG, t) =>
      if he : ∃ eH : H.coe.edgeSet, Sym2.map Subtype.val eH.1 = eG.1 then
        let eH := he.choose
        let base := edgeEndProd z eH.1 / γ
        if t = v₀ eH then πk eH ^ 3 * base else πk eH * base
      else 0

/-- Definitional expansion of `signedForwardVec`. -/
theorem signedForwardVec_def {V : Type*} {G : SimpleGraph V} {H : G.Subgraph}
    (k : ℕ) (v₀ : H.coe.edgeSet → Fin (k - 2)) (γ : ℂ)
    (z : H.verts → ℂ) (πk : H.coe.edgeSet → ℂ) :
    signedForwardVec k v₀ γ z πk = fun v ↦ by
      classical
      exact match v with
      | Sum.inl i => if hi : i ∈ H.verts then z ⟨i, hi⟩ ^ 2 else 0
      | Sum.inr (eG, t) =>
          if he : ∃ eH : H.coe.edgeSet, Sym2.map Subtype.val eH.1 = eG.1 then
            let eH := he.choose
            let base := edgeEndProd z eH.1 / γ
            if t = v₀ eH then πk eH ^ 3 * base else πk eH * base
          else 0 := rfl

@[simp, grind =]
theorem signedForwardVec_inl_of_mem {V : Type*} {G : SimpleGraph V} {H : G.Subgraph}
    (k : ℕ) (v₀ : H.coe.edgeSet → Fin (k - 2)) (γ : ℂ)
    (z : H.verts → ℂ) (πk : H.coe.edgeSet → ℂ) {i : V} (hi : i ∈ H.verts) :
    signedForwardVec k v₀ γ z πk (Sum.inl i) = z ⟨i, hi⟩ ^ 2 := by
  classical
  simp [signedForwardVec_def, hi]

@[simp, grind =]
theorem signedForwardVec_inl_of_notMem {V : Type*} {G : SimpleGraph V} {H : G.Subgraph}
    (k : ℕ) (v₀ : H.coe.edgeSet → Fin (k - 2)) (γ : ℂ)
    (z : H.verts → ℂ) (πk : H.coe.edgeSet → ℂ) {i : V} (hi : i ∉ H.verts) :
    signedForwardVec k v₀ γ z πk (Sum.inl i) = 0 := by
  classical
  simp [signedForwardVec_def, hi]

/-- Value of `signedForwardVec` at the distinguished auxiliary vertex `v₀ eH` of an edge
`eH` of `H`. -/
theorem signedForwardVec_inr_of_mem_eq {V : Type*} {G : SimpleGraph V} {H : G.Subgraph}
    (k : ℕ) (v₀ : H.coe.edgeSet → Fin (k - 2)) (γ : ℂ)
    (z : H.verts → ℂ) (πk : H.coe.edgeSet → ℂ) {eG : G.edgeSet} {eH : H.coe.edgeSet}
    (he : Sym2.map Subtype.val eH.1 = eG.1) {t : Fin (k - 2)} (ht : t = v₀ eH) :
    signedForwardVec k v₀ γ z πk (Sum.inr (eG, t)) =
      πk eH ^ 3 * (edgeEndProd z eH.1 / γ) := by
  classical
  have hex : ∃ eH' : H.coe.edgeSet, Sym2.map Subtype.val eH'.1 = eG.1 := ⟨eH, he⟩
  have hch : hex.choose = eH :=
    Subtype.ext (Sym2.map.injective Subtype.val_injective (hex.choose_spec.trans he.symm))
  simp [signedForwardVec_def, hex, hch, ht]

/-- Value of `signedForwardVec` at a non-distinguished auxiliary vertex `t ≠ v₀ eH` of an edge
`eH` of `H`. -/
theorem signedForwardVec_inr_of_mem_ne {V : Type*} {G : SimpleGraph V} {H : G.Subgraph}
    (k : ℕ) (v₀ : H.coe.edgeSet → Fin (k - 2)) (γ : ℂ)
    (z : H.verts → ℂ) (πk : H.coe.edgeSet → ℂ) {eG : G.edgeSet} {eH : H.coe.edgeSet}
    (he : Sym2.map Subtype.val eH.1 = eG.1) {t : Fin (k - 2)} (ht : t ≠ v₀ eH) :
    signedForwardVec k v₀ γ z πk (Sum.inr (eG, t)) =
      πk eH * (edgeEndProd z eH.1 / γ) := by
  classical
  have hex : ∃ eH' : H.coe.edgeSet, Sym2.map Subtype.val eH'.1 = eG.1 := ⟨eH, he⟩
  have hch : hex.choose = eH :=
    Subtype.ext (Sym2.map.injective Subtype.val_injective (hex.choose_spec.trans he.symm))
  simp [signedForwardVec_def, hex, hch, ht]

/-- `signedForwardVec` vanishes at every auxiliary vertex of a graph edge `eG` not in `H`. -/
theorem signedForwardVec_inr_of_notMem {V : Type*} {G : SimpleGraph V} {H : G.Subgraph}
    (k : ℕ) (v₀ : H.coe.edgeSet → Fin (k - 2)) (γ : ℂ)
    (z : H.verts → ℂ) (πk : H.coe.edgeSet → ℂ) {eG : G.edgeSet}
    (he : ¬ ∃ eH : H.coe.edgeSet, Sym2.map Subtype.val eH.1 = eG.1) (t : Fin (k - 2)) :
    signedForwardVec k v₀ γ z πk (Sum.inr (eG, t)) = 0 := by
  classical
  simp [signedForwardVec_def, he]

end ForwardAnsatz

section ForwardTheorems

private lemma mem_verts_of_sym2_map_eq {V : Type*} {G : SimpleGraph V} {H : G.Subgraph}
    {eH : H.coe.edgeSet} {i j : V} (he : Sym2.map Subtype.val eH.1 = s(i, j)) :
    i ∈ H.verts ∧ j ∈ H.verts := by
  have hi : i ∈ Sym2.map Subtype.val eH.1 := he ▸ Sym2.mem_mk_left i j
  have hj : j ∈ Sym2.map Subtype.val eH.1 := he ▸ Sym2.mem_mk_right i j
  obtain ⟨a, _, rfl⟩ := Sym2.mem_map.mp hi
  obtain ⟨c, _, rfl⟩ := Sym2.mem_map.mp hj
  exact ⟨a.2, c.2⟩

private lemma not_exists_edge_of_notMem_left {V : Type*} {G : SimpleGraph V} {H : G.Subgraph}
    {i j : V} (hi : i ∉ H.verts) :
    ¬ ∃ eH : H.coe.edgeSet, Sym2.map Subtype.val eH.1 = s(i, j) := by
  rintro ⟨eH, heH⟩
  exact hi (mem_verts_of_sym2_map_eq heH).1

private lemma prod_inr_signedForwardVec {V : Type*} {G : SimpleGraph V} {H : G.Subgraph}
    {π : H.coe.edgeSet → ℤˣ} {k : ℕ} (hk : 3 ≤ k) (v₀ : H.coe.edgeSet → Fin (k - 2))
    {lam β γ : ℂ} (hβ : β ≠ 0) (hγ2 : γ ^ 2 = lam) (hγk : γ ^ k = β) (z : H.verts → ℂ)
    {πk : H.coe.edgeSet → ℂ} (hπk : ∀ eH, πk eH ^ k = ((π eH : ℤ) : ℂ))
    {eG : G.edgeSet} {eH : H.coe.edgeSet} (he : Sym2.map Subtype.val eH.1 = eG.1) :
    ∏ t : Fin (k - 2), signedForwardVec k v₀ γ z πk (Sum.inr (eG, t)) =
      (lam / β) * ((π eH : ℤ) : ℂ) * edgeEndProd z eH.1 ^ (k - 2) := by
  have hγ_ne : γ ≠ 0 := fun hγ0 ↦ hβ (by rw [← hγk, hγ0, zero_pow (by omega)])
  have hsplit := Finset.mul_prod_erase (Finset.univ : Finset (Fin (k - 2)))
    (fun t ↦ signedForwardVec k v₀ γ z πk (Sum.inr (eG, t))) (Finset.mem_univ (v₀ eH))
  rw [← hsplit, signedForwardVec_inr_of_mem_eq k v₀ γ z πk he rfl]
  have hrest :
      ∏ t ∈ Finset.univ.erase (v₀ eH),
          signedForwardVec k v₀ γ z πk (Sum.inr (eG, t)) =
        (πk eH * (edgeEndProd z eH.1 / γ)) ^ (k - 3) := by
    rw [Finset.prod_congr rfl fun t ht ↦
      signedForwardVec_inr_of_mem_ne k v₀ γ z πk he (Finset.mem_erase.mp ht).1]
    rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin, Nat.sub_sub]
  rw [hrest, mul_pow, div_pow]
  have hk_add : 3 + (k - 3) = k := by omega
  have hπk_pow : πk eH ^ 3 * πk eH ^ (k - 3) = ((π eH : ℤ) : ℂ) := by
    rw [← pow_add, hk_add, hπk eH]
  have hγ_pow : γ * γ ^ (k - 3) = γ ^ (k - 2) := by
    rw [← pow_succ', show (k - 3) + 1 = k - 2 by omega]
  have hp_pow : edgeEndProd z eH.1 * edgeEndProd z eH.1 ^ (k - 3) =
      edgeEndProd z eH.1 ^ (k - 2) := by
    rw [← pow_succ', show (k - 3) + 1 = k - 2 by omega]
  have hlam_γ : lam * γ ^ (k - 2) = β := by
    rw [← hγ2, ← pow_add, show 2 + (k - 2) = k by omega, hγk]
  have hγ_pow_ne : γ ^ (k - 2) ≠ 0 := pow_ne_zero _ hγ_ne
  have hinv : (1 : ℂ) / γ ^ (k - 2) = lam / β := by
    rw [div_eq_div_iff hγ_pow_ne hβ, one_mul, ← hlam_γ, mul_comm]
  calc
    πk eH ^ 3 * (edgeEndProd z eH.1 / γ) *
        (πk eH ^ (k - 3) * (edgeEndProd z eH.1 ^ (k - 3) / γ ^ (k - 3)))
        = (πk eH ^ 3 * πk eH ^ (k - 3)) *
            (edgeEndProd z eH.1 * edgeEndProd z eH.1 ^ (k - 3)) / (γ * γ ^ (k - 3)) := by ring
    _ = ((π eH : ℤ) : ℂ) * edgeEndProd z eH.1 ^ (k - 2) * (1 / γ ^ (k - 2)) := by
          rw [hπk_pow, hp_pow, hγ_pow]; ring
    _ = (lam / β) * ((π eH : ℤ) : ℂ) * edgeEndProd z eH.1 ^ (k - 2) := by
          rw [hinv]; ring

private lemma aux_eq_of_mem_eq {V : Type*} {G : SimpleGraph V} {H : G.Subgraph}
    {π : H.coe.edgeSet → ℤˣ} {k : ℕ} (hk : 3 ≤ k) (v₀ : H.coe.edgeSet → Fin (k - 2))
    {lam γ : ℂ} (hγ_ne : γ ≠ 0) (hγ2 : γ ^ 2 = lam)
    (z : H.verts → ℂ) {πk : H.coe.edgeSet → ℂ} (hπk : ∀ eH, πk eH ^ k = ((π eH : ℤ) : ℂ))
    {eG : G.edgeSet} {eH : H.coe.edgeSet} (he : Sym2.map Subtype.val eH.1 = eG.1)
    {i j : V} (hij : eG.1 = s(i, j)) {t : Fin (k - 2)} (ht : t = v₀ eH) :
    lam * signedForwardVec k v₀ γ z πk (Sum.inr (eG, t)) ^ (k - 1) =
      signedForwardVec k v₀ γ z πk (Sum.inl i) *
        signedForwardVec k v₀ γ z πk (Sum.inl j) *
        ∏ s ∈ Finset.univ.erase t,
          signedForwardVec k v₀ γ z πk (Sum.inr (eG, s)) := by
  obtain ⟨hi, hj⟩ := mem_verts_of_sym2_map_eq (he.trans hij)
  have heH_eq : eH.1 = s(⟨i, hi⟩, ⟨j, hj⟩) :=
    Sym2.map.injective Subtype.val_injective (by simpa [Sym2.map_mk] using he.trans hij)
  let p : ℂ := z ⟨i, hi⟩ * z ⟨j, hj⟩
  have hp_eq : edgeEndProd z eH.1 = p := by
    rw [heH_eq, edgeEndProd_mk]
  rw [signedForwardVec_inr_of_mem_eq k v₀ γ z πk he ht, hp_eq,
    signedForwardVec_inl_of_mem k v₀ γ z πk hi,
    signedForwardVec_inl_of_mem k v₀ γ z πk hj]
  have hprod :
      ∏ s ∈ Finset.univ.erase t,
          signedForwardVec k v₀ γ z πk (Sum.inr (eG, s)) =
        (πk eH * (p / γ)) ^ (k - 3) := by
    rw [Finset.prod_congr rfl fun s hs ↦
      signedForwardVec_inr_of_mem_ne k v₀ γ z πk he (ht ▸ (Finset.mem_erase.mp hs).1)]
    rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin, hp_eq, Nat.sub_sub]
  rw [hprod]
  have hπk_pow : (πk eH ^ 3) ^ (k - 1) = πk eH ^ (k - 3) := by
    rw [← pow_mul, show 3 * (k - 1) = 2 * k + (k - 3) by omega, pow_add,
      mul_comm 2 k, pow_mul, hπk eH]
    have hπ_sq : (((π eH : ℤ) : ℂ) ^ 2) = 1 := by
      rcases Int.units_eq_one_or (π eH) with h1 | h1 <;> simp [h1]
    rw [hπ_sq, one_mul]
  have hp_pow : p ^ (k - 1) = p ^ 2 * p ^ (k - 3) := by
    rw [← pow_add, show 2 + (k - 3) = k - 1 by omega]
  have hγ_pow : γ ^ (k - 1) = γ ^ 2 * γ ^ (k - 3) := by
    rw [← pow_add, show 2 + (k - 3) = k - 1 by omega]
  have hγ_pow_ne : γ ^ (k - 3) ≠ 0 := pow_ne_zero _ hγ_ne
  calc
    lam * (πk eH ^ 3 * (p / γ)) ^ (k - 1)
        = γ ^ 2 * (πk eH ^ 3) ^ (k - 1) * (p / γ) ^ (k - 1) := by
            rw [← hγ2]; ring
    _ = γ ^ 2 * πk eH ^ (k - 3) * (p ^ (k - 1) / γ ^ (k - 1)) := by
          rw [hπk_pow, div_pow]
    _ = γ ^ 2 * πk eH ^ (k - 3) * ((p ^ 2 * p ^ (k - 3)) / (γ ^ 2 * γ ^ (k - 3))) := by
          rw [hp_pow, hγ_pow]
    _ = z ⟨i, hi⟩ ^ 2 * z ⟨j, hj⟩ ^ 2 * (πk eH * (p / γ)) ^ (k - 3) := by
          rw [mul_pow (πk eH) (p / γ), div_pow p γ]
          field_simp [hγ_ne, hγ_pow_ne]
          ring

private lemma aux_eq_of_mem_ne {V : Type*} {G : SimpleGraph V} {H : G.Subgraph}
    {k : ℕ} (hk : 3 ≤ k) (v₀ : H.coe.edgeSet → Fin (k - 2))
    {lam γ : ℂ} (hγ_ne : γ ≠ 0) (hγ2 : γ ^ 2 = lam)
    (z : H.verts → ℂ) (πk : H.coe.edgeSet → ℂ)
    {eG : G.edgeSet} {eH : H.coe.edgeSet} (he : Sym2.map Subtype.val eH.1 = eG.1)
    {i j : V} (hij : eG.1 = s(i, j)) {t : Fin (k - 2)} (ht : t ≠ v₀ eH) :
    lam * signedForwardVec k v₀ γ z πk (Sum.inr (eG, t)) ^ (k - 1) =
      signedForwardVec k v₀ γ z πk (Sum.inl i) *
        signedForwardVec k v₀ γ z πk (Sum.inl j) *
        ∏ s ∈ Finset.univ.erase t,
          signedForwardVec k v₀ γ z πk (Sum.inr (eG, s)) := by
  have hk4 : 4 ≤ k := by
    by_contra hklt
    have hk3 : k = 3 := by omega
    subst hk3
    exact ht (Fin.ext (by omega))
  obtain ⟨hi, hj⟩ := mem_verts_of_sym2_map_eq (he.trans hij)
  have heH_eq : eH.1 = s(⟨i, hi⟩, ⟨j, hj⟩) :=
    Sym2.map.injective Subtype.val_injective (by simpa [Sym2.map_mk] using he.trans hij)
  let p : ℂ := z ⟨i, hi⟩ * z ⟨j, hj⟩
  have hp_eq : edgeEndProd z eH.1 = p := by
    rw [heH_eq, edgeEndProd_mk]
  rw [signedForwardVec_inr_of_mem_ne k v₀ γ z πk he ht, hp_eq,
    signedForwardVec_inl_of_mem k v₀ γ z πk hi,
    signedForwardVec_inl_of_mem k v₀ γ z πk hj]
  have hv₀_mem : v₀ eH ∈ Finset.univ.erase t := Finset.mem_erase.mpr ⟨ht.symm, Finset.mem_univ _⟩
  have hsplit := Finset.mul_prod_erase (Finset.univ.erase t)
    (fun s ↦ signedForwardVec k v₀ γ z πk (Sum.inr (eG, s))) hv₀_mem
  rw [← hsplit, signedForwardVec_inr_of_mem_eq k v₀ γ z πk he rfl, hp_eq]
  have hrest :
      ∏ s ∈ (Finset.univ.erase t).erase (v₀ eH),
          signedForwardVec k v₀ γ z πk (Sum.inr (eG, s)) =
        (πk eH * (p / γ)) ^ (k - 4) := by
    rw [Finset.prod_congr rfl fun s hs ↦
      signedForwardVec_inr_of_mem_ne k v₀ γ z πk he (Finset.mem_erase.mp hs).1]
    rw [Finset.prod_const, Finset.card_erase_of_mem hv₀_mem,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin, hp_eq,
      Nat.sub_sub, Nat.sub_sub]
  rw [hrest, ← hγ2]
  have hπk_pow : πk eH ^ (k - 1) = πk eH ^ 3 * πk eH ^ (k - 4) := by
    rw [← pow_add, show 3 + (k - 4) = k - 1 by omega]
  have hp_pow : p ^ (k - 1) = p ^ 2 * p * p ^ (k - 4) := by
    rw [← pow_succ, ← pow_add, show 2 + 1 + (k - 4) = k - 1 by omega]
  have hγ_pow : γ ^ (k - 1) = γ ^ 2 * γ * γ ^ (k - 4) := by
    rw [← pow_succ, ← pow_add, show 2 + 1 + (k - 4) = k - 1 by omega]
  have hγ_pow_ne : γ ^ (k - 4) ≠ 0 := pow_ne_zero _ hγ_ne
  rw [mul_pow (πk eH) (p / γ), div_pow p γ, mul_pow (πk eH) (p / γ), div_pow p γ,
    hπk_pow, hp_pow, hγ_pow]
  field_simp [hγ_ne, hγ_pow_ne]
  ring

private lemma signedForwardVec_isEigenvector_inl {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {H : G.Subgraph} {π : H.coe.edgeSet → ℤˣ} {k : ℕ}
    (hk : 3 ≤ k) (v₀ : H.coe.edgeSet → Fin (k - 2))
    {lam β γ : ℂ} (hβ : β ≠ 0) (hγ2 : γ ^ 2 = lam) (hγk : γ ^ k = β)
    {y z : H.verts → ℂ}
    (hy_eq : ∀ i' : H.verts,
      ∑ᶠ j' : H.verts,
        (({ ground := H.coe, sign := π } : SimpleGraph.SignedGraph H.verts).adjMatrix ℂ)
          i' j' * y j' = β * y i')
    (hz : ∀ i, z i ^ k = y i)
    {πk : H.coe.edgeSet → ℂ} (hπk : ∀ eH, πk eH ^ k = ((π eH : ℤ) : ℂ)) (i : V) :
    lam * signedForwardVec k v₀ γ z πk (Sum.inl i) ^ (k - 1) =
      ∑ j : V, if h : G.Adj i j then
        signedForwardVec k v₀ γ z πk (Sum.inl j) *
          ∏ t : Fin (k - 2), signedForwardVec k v₀ γ z πk (Sum.inr (⟨s(i, j), h⟩, t))
      else 0 := by
  classical
  let S : SimpleGraph.SignedGraph H.verts := { ground := H.coe, sign := π }
  by_cases hi : i ∈ H.verts
  · let i' : H.verts := ⟨i, hi⟩
    rw [signedForwardVec_inl_of_mem k v₀ γ z πk hi]
    have hlhs : lam * (z i' ^ 2) ^ (k - 1) = lam * (z i' ^ (k - 2) * y i') := by
      rw [← pow_mul, show 2 * (k - 1) = (k - 2) + k by omega, pow_add, hz i']
    rw [hlhs]
    have hterm : ∀ j : V,
        (if h : G.Adj i j then
          signedForwardVec k v₀ γ z πk (Sum.inl j) *
            ∏ t : Fin (k - 2),
              signedForwardVec k v₀ γ z πk (Sum.inr (⟨s(i, j), h⟩, t))
        else 0) =
        if hj : j ∈ H.verts then
          (lam / β) * z i' ^ (k - 2) * (S.adjMatrix ℂ i' ⟨j, hj⟩ * y ⟨j, hj⟩)
        else 0 := fun j ↦ by
      by_cases hj : j ∈ H.verts
      · rw [dite_eq_left hj]
        let j' : H.verts := ⟨j, hj⟩
        by_cases hadjH : H.Adj i j
        · have hadjG : G.Adj i j := H.adj_sub hadjH
          rw [dite_eq_left hadjG, signedForwardVec_inl_of_mem k v₀ γ z πk hj]
          let eH : H.coe.edgeSet := ⟨s(i', j'), hadjH⟩
          have he : Sym2.map Subtype.val eH.1 = (⟨s(i, j), hadjG⟩ : G.edgeSet).1 := by
            simp [eH, i', j', Sym2.map_mk]
          rw [prod_inr_signedForwardVec hk v₀ hβ hγ2 hγk z hπk he]
          have hep : edgeEndProd z eH.1 = z i' * z j' := rfl
          have hweight : S.adjMatrix ℂ i' j' = ((π eH : ℤ) : ℂ) :=
            S.adjMatrix_apply_of_adj ℂ (show H.coe.Adj i' j' from hadjH)
          rw [hep, hweight, mul_pow]
          have hz_sq : z j' ^ 2 * z j' ^ (k - 2) = y j' := by
            rw [← pow_add, show 2 + (k - 2) = k by omega, hz j']
          calc
            z j' ^ 2 * ((lam / β) * ((π eH : ℤ) : ℂ) * (z i' ^ (k - 2) * z j' ^ (k - 2)))
                = (lam / β) * z i' ^ (k - 2) *
                    (((π eH : ℤ) : ℂ) * (z j' ^ 2 * z j' ^ (k - 2))) := by ring
            _ = (lam / β) * z i' ^ (k - 2) * (((π eH : ℤ) : ℂ) * y j') := by rw [hz_sq]
        · have hnotH : ¬ H.coe.Adj i' j' := hadjH
          rw [S.adjMatrix_apply_of_not_adj ℂ hnotH, zero_mul, mul_zero]
          split_ifs with hadjG
          · have hno : ¬ ∃ eH : H.coe.edgeSet,
                Sym2.map Subtype.val eH.1 = (⟨s(i, j), hadjG⟩ : G.edgeSet).1 := by
              rintro ⟨eH, heH⟩
              have heH_eq : eH.1 = s(i', j') :=
                Sym2.map.injective Subtype.val_injective
                  (by simpa [i', j', Sym2.map_mk] using heH)
              have hadj_coe : H.coe.Adj i' j' := by
                change s(i', j') ∈ H.coe.edgeSet
                rw [← heH_eq]
                exact eH.2
              exact hadjH hadj_coe
            let t₀ : Fin (k - 2) := ⟨0, by omega⟩
            have hzero : signedForwardVec k v₀ γ z πk
                (Sum.inr (⟨s(i, j), hadjG⟩, t₀)) = 0 :=
              signedForwardVec_inr_of_notMem k v₀ γ z πk hno t₀
            rw [Finset.prod_eq_zero (Finset.mem_univ t₀) hzero, mul_zero]
          · rfl
      · rw [dite_eq_right hj]
        split_ifs with hadjG
        · rw [signedForwardVec_inl_of_notMem k v₀ γ z πk hj, zero_mul]
        · rfl
    simp_rw [hterm]
    rw [← Fintype.sum_subtype_add_sum_subtype (fun j : V ↦ j ∈ H.verts)]
    have hsecond :
        ∑ j : {x : V // x ∉ H.verts},
          (if hj : j.1 ∈ H.verts then
            (lam / β) * z i' ^ (k - 2) *
              (S.adjMatrix ℂ i' ⟨j.1, hj⟩ * y ⟨j.1, hj⟩)
          else 0) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ dite_eq_right j.2
    have hfirst :
        ∑ j : H.verts,
          (if hj : j.1 ∈ H.verts then
            (lam / β) * z i' ^ (k - 2) *
              (S.adjMatrix ℂ i' ⟨j.1, hj⟩ * y ⟨j.1, hj⟩)
          else 0) =
        ∑ j' : H.verts,
          (lam / β) * z i' ^ (k - 2) * (S.adjMatrix ℂ i' j' * y j') :=
      Finset.sum_congr rfl fun j' _ ↦ dite_eq_left j'.2
    rw [hsecond, add_zero, hfirst, ← Finset.mul_sum]
    have hrow : ∑ j' : H.verts, S.adjMatrix ℂ i' j' * y j' = β * y i' := by
      simpa [finsum_eq_sum_of_fintype] using hy_eq i'
    rw [hrow]
    field_simp [hβ]
  · rw [signedForwardVec_inl_of_notMem k v₀ γ z πk hi, zero_pow (by omega), mul_zero]
    symm
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    split_ifs with hadjG
    · let t₀ : Fin (k - 2) := ⟨0, by omega⟩
      have hzero : signedForwardVec k v₀ γ z πk (Sum.inr (⟨s(i, j), hadjG⟩, t₀)) = 0 :=
        signedForwardVec_inr_of_notMem k v₀ γ z πk (not_exists_edge_of_notMem_left hi) t₀
      rw [Finset.prod_eq_zero (Finset.mem_univ t₀) hzero, mul_zero]
    · rfl

private lemma signedForwardVec_isEigenvector_inr {V : Type*} {G : SimpleGraph V}
    {H : G.Subgraph} {π : H.coe.edgeSet → ℤˣ} {k : ℕ}
    (hk : 3 ≤ k) (hInd : k = 3 → H.IsInduced) (v₀ : H.coe.edgeSet → Fin (k - 2))
    {lam γ : ℂ} (hγ_ne : γ ≠ 0) (hγ2 : γ ^ 2 = lam)
    (z : H.verts → ℂ) {πk : H.coe.edgeSet → ℂ} (hπk : ∀ eH, πk eH ^ k = ((π eH : ℤ) : ℂ))
    (eG : G.edgeSet) (i j : V) (hij : eG.1 = s(i, j)) (t : Fin (k - 2)) :
    lam * signedForwardVec k v₀ γ z πk (Sum.inr (eG, t)) ^ (k - 1) =
      signedForwardVec k v₀ γ z πk (Sum.inl i) *
        signedForwardVec k v₀ γ z πk (Sum.inl j) *
        ∏ s ∈ Finset.univ.erase t,
          signedForwardVec k v₀ γ z πk (Sum.inr (eG, s)) := by
  classical
  by_cases hex : ∃ eH : H.coe.edgeSet, Sym2.map Subtype.val eH.1 = eG.1
  · obtain ⟨eH, he⟩ := hex
    by_cases ht : t = v₀ eH
    · exact aux_eq_of_mem_eq hk v₀ hγ_ne hγ2 z hπk he hij ht
    · exact aux_eq_of_mem_ne hk v₀ hγ_ne hγ2 z πk he hij ht
  · rw [signedForwardVec_inr_of_notMem k v₀ γ z πk hex t, zero_pow (by omega), mul_zero]
    by_cases hk3 : k = 3
    · subst hk3
      have hnot_both : ¬ (i ∈ H.verts ∧ j ∈ H.verts) := fun ⟨hi, hj⟩ ↦ by
        have hadjG : G.Adj i j := by
          change s(i, j) ∈ G.edgeSet
          rw [← hij]
          exact eG.2
        have hadjH : H.Adj i j := hInd rfl hi hj hadjG
        exact hex ⟨⟨s(⟨i, hi⟩, ⟨j, hj⟩), hadjH⟩, by simpa [Sym2.map_mk] using hij.symm⟩
      by_cases hi : i ∈ H.verts
      · have hj : j ∉ H.verts := fun hj ↦ hnot_both ⟨hi, hj⟩
        rw [signedForwardVec_inl_of_notMem 3 v₀ γ z πk hj, mul_zero, zero_mul]
      · rw [signedForwardVec_inl_of_notMem 3 v₀ γ z πk hi, zero_mul, zero_mul]
    · have hne_empty : (Finset.univ.erase t : Finset (Fin (k - 2))).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ t), Finset.card_univ,
          Fintype.card_fin]
        omega
      obtain ⟨s₀, hs₀⟩ := hne_empty
      have hzero : signedForwardVec k v₀ γ z πk (Sum.inr (eG, s₀)) = 0 :=
        signedForwardVec_inr_of_notMem k v₀ γ z πk hex s₀
      rw [Finset.prod_eq_zero hs₀ hzero, mul_zero]

/-- **Forward eigenvector theorem**: if `(β, y)` is a complex eigenpair of a signed subgraph
`(H, π)` of `G` with `β ≠ 0` (induced when `k = 3`), and `γ, z, πk` satisfy `γ ^ 2 = lam`,
`γ ^ k = β`, `z i ^ k = y i`, and `πk eH ^ k = π eH`, then
`(lam, signedForwardVec k v₀ γ z πk)` is a complex adjacency eigenpair of `G.powerHypergraph k`. -/
theorem signedForwardVec_isEigenvector {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {H : G.Subgraph} {π : H.coe.edgeSet → ℤˣ} {k : ℕ}
    (hk : 3 ≤ k) (hInd : k = 3 → H.IsInduced) (v₀ : H.coe.edgeSet → Fin (k - 2))
    {lam β γ : ℂ} (hβ : β ≠ 0) (hγ2 : γ ^ 2 = lam) (hγk : γ ^ k = β)
    {y z : H.verts → ℂ}
    (hy : IsMatrixEigenvector
      (({ ground := H.coe, sign := π } : SimpleGraph.SignedGraph H.verts).adjMatrix ℂ) β y)
    (hz : ∀ i, z i ^ k = y i)
    {πk : H.coe.edgeSet → ℂ} (hπk : ∀ eH, πk eH ^ k = ((π eH : ℤ) : ℂ)) :
    Hypermatrix.IsEigenvector (R := ℂ) ((G.powerHypergraph k).adjTensor k).toComplex lam
      (signedForwardVec k v₀ γ z πk) := by
  let S : SimpleGraph.SignedGraph H.verts := { ground := H.coe, sign := π }
  have hγ_ne : γ ≠ 0 := fun hγ0 ↦ hβ (by rw [← hγk, hγ0, zero_pow (by omega)])
  obtain ⟨hy_ne, hy_eq⟩ := (isMatrixEigenvector_iff (S.adjMatrix ℂ) β y).mp hy
  rw [G.powerHypergraph_isEigenvector_iff (by omega)]
  refine ⟨?_,
    signedForwardVec_isEigenvector_inl hk v₀ hβ hγ2 hγk hy_eq hz hπk,
    signedForwardVec_isEigenvector_inr hk hInd v₀ hγ_ne hγ2 z hπk⟩
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hy_ne
  simp only [Pi.zero_apply] at hi₀
  have hz_ne : z i₀ ≠ 0 := fun hz0 ↦ hi₀ (by rw [← hz i₀, hz0, zero_pow (by omega)])
  intro h0
  have hval := congrFun h0 (Sum.inl i₀.1)
  rw [signedForwardVec_inl_of_mem k v₀ γ z πk i₀.2, Pi.zero_apply] at hval
  exact pow_ne_zero 2 hz_ne hval

private lemma exists_pow_nat_eq_complex (z : ℂ) {k : ℕ} (hk : 0 < k) :
    ∃ r : ℂ, r ^ k = z := by
  by_cases hz : z = 0
  · exact ⟨0, by rw [hz, zero_pow hk.ne']⟩
  · refine ⟨Complex.exp (Complex.log z / k), ?_⟩
    rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hk.ne'),
      Complex.exp_log hz]

/-- Existence of a sign choice `(π', β') ∈ {(π, β), (-π, -β)}` and complex roots
`γ ^ 2 = lam`, `γ ^ k = β'`, `z i ^ k = y i`, `πk eH ^ k = π' eH` turning an eigenpair `(β, y)`
of `(H, π)` (`β ≠ 0`, induced when `k = 3`) into an eigenvector of `G.powerHypergraph k` for
any `lam` with `lam ^ k = β ^ 2`. When `k` is odd, `πk` may be taken equal to `π'`. -/
theorem exists_signedForwardVec_isEigenvector {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {H : G.Subgraph} {π : H.coe.edgeSet → ℤˣ} {k : ℕ}
    (hk : 3 ≤ k) (hInd : k = 3 → H.IsInduced) (v₀ : H.coe.edgeSet → Fin (k - 2))
    {lam β : ℂ} (hβ : β ≠ 0) (hlam : lam ^ k = β ^ 2) {y : H.verts → ℂ}
    (hy : IsMatrixEigenvector
      (({ ground := H.coe, sign := π } : SimpleGraph.SignedGraph H.verts).adjMatrix ℂ) β y) :
    ∃ (π' : H.coe.edgeSet → ℤˣ) (β' γ : ℂ) (z : H.verts → ℂ) (πk : H.coe.edgeSet → ℂ),
      ((π' = π ∧ β' = β) ∨ (π' = -π ∧ β' = -β)) ∧
      γ ^ 2 = lam ∧
      γ ^ k = β' ∧
      IsMatrixEigenvector
        (({ ground := H.coe, sign := π' } : SimpleGraph.SignedGraph H.verts).adjMatrix ℂ) β' y ∧
      (∀ i, z i ^ k = y i) ∧
      (∀ eH, πk eH ^ k = ((π' eH : ℤ) : ℂ)) ∧
      (Odd k → ∀ eH, πk eH = ((π' eH : ℤ) : ℂ)) ∧
      Hypermatrix.IsEigenvector (R := ℂ) ((G.powerHypergraph k).adjTensor k).toComplex lam
        (signedForwardVec k v₀ γ z πk) := by
  classical
  have hk_pos : 0 < k := by omega
  obtain ⟨γ, hγ2⟩ := exists_pow_nat_eq_complex lam (by norm_num : 0 < 2)
  have hγk_sq : (γ ^ k) ^ 2 = β ^ 2 := by
    rw [← pow_mul, mul_comm k 2, pow_mul, hγ2, hlam]
  have hpm : γ ^ k = β ∨ γ ^ k = -β := by
    have hprod : (γ ^ k - β) * (γ ^ k + β) = 0 := by
      have hdiff : (γ ^ k - β) * (γ ^ k + β) = (γ ^ k) ^ 2 - β ^ 2 := by ring
      rw [hdiff, hγk_sq, sub_self]
    rcases mul_eq_zero.mp hprod with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (add_eq_zero_iff_eq_neg.mp h)
  have hcases : ∃ (π' : H.coe.edgeSet → ℤˣ) (β' : ℂ),
      ((π' = π ∧ β' = β) ∨ (π' = -π ∧ β' = -β)) ∧
      β' ≠ 0 ∧
      γ ^ k = β' ∧
      IsMatrixEigenvector
        (({ ground := H.coe, sign := π' } : SimpleGraph.SignedGraph H.verts).adjMatrix ℂ)
        β' y := by
    rcases hpm with hγk | hγk
    · exact ⟨π, β, Or.inl ⟨rfl, rfl⟩, hβ, hγk, hy⟩
    · refine ⟨-π, -β, Or.inr ⟨rfl, rfl⟩, neg_ne_zero.mpr hβ, hγk, ?_⟩
      exact (isMatrixEigenvector_neg_signedGraph_iff
        ({ ground := H.coe, sign := π } : SimpleGraph.SignedGraph H.verts) β y).mpr hy
  obtain ⟨π', β', hrel, hβ', hγk, hy'⟩ := hcases
  let z : H.verts → ℂ := fun i ↦ (exists_pow_nat_eq_complex (y i) hk_pos).choose
  have hz : ∀ i, z i ^ k = y i := fun i ↦
    (exists_pow_nat_eq_complex (y i) hk_pos).choose_spec
  let πk : H.coe.edgeSet → ℂ := fun eH ↦
    if Odd k then ((π' eH : ℤ) : ℂ)
    else (exists_pow_nat_eq_complex ((π' eH : ℤ) : ℂ) hk_pos).choose
  have hπk : ∀ eH, πk eH ^ k = ((π' eH : ℤ) : ℂ) := fun eH ↦ by
    dsimp only [πk]
    split_ifs with hk_odd
    · rcases Int.units_eq_one_or (π' eH) with h1 | h1
      · simp [h1]
      · simp [h1, hk_odd.neg_one_pow]
    · exact (exists_pow_nat_eq_complex ((π' eH : ℤ) : ℂ) hk_pos).choose_spec
  have hπk_odd : Odd k → ∀ eH, πk eH = ((π' eH : ℤ) : ℂ) := fun hk_odd eH ↦ by
    dsimp only [πk]
    split_ifs
    rfl
  exact ⟨π', β', γ, z, πk, hrel, hγ2, hγk, hy', hz, hπk, hπk_odd,
    signedForwardVec_isEigenvector hk hInd v₀ hβ' hγ2 hγk hy' hz hπk⟩

/-- Forward spectral characterization for `k`-power hypergraphs (`k ≥ 3`): if a signed subgraph
`(H, π)` of `G` (induced when `k = 3`) has a nonzero complex eigenvalue `β`, then every complex
root `lam` of `lam ^ k = β ^ 2` is a complex adjacency eigenvalue of `G.powerHypergraph k`. -/
theorem isEigenvalue_powerHypergraph_of_signedSubgraph {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {H : G.Subgraph} {π : H.coe.edgeSet → ℤˣ}
    {k : ℕ} (hk : 3 ≤ k) (hInd : k = 3 → H.IsInduced) {β lam : ℂ} (hβ : β ≠ 0)
    (hEig : IsMatrixEigenvalue
      (({ ground := H.coe, sign := π } : SimpleGraph.SignedGraph H.verts).adjMatrix ℂ) β)
    (hlam : lam ^ k = β ^ 2) :
    Hypermatrix.IsEigenvalue (R := ℂ) ((G.powerHypergraph k).adjTensor k).toComplex lam := by
  obtain ⟨y, hy⟩ := (isMatrixEigenvalue_iff _ _).mp hEig
  let v₀ : H.coe.edgeSet → Fin (k - 2) := fun _ ↦ ⟨0, by omega⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hvec⟩ :=
    exists_signedForwardVec_isEigenvector hk hInd v₀ hβ hlam hy
  exact hvec.isEigenvalue

end ForwardTheorems

end Papers.arxiv_2209_03709
