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
public import Papers.arxiv_2205_08795.ShiftedLattice
public import Papers.arxiv_2205_08795.ThresholdEigenLattice
public import Papers.arxiv_2205_08795.CyclicAnnihilatorGraph
public import PaperLib.GroupTheory.FiniteAbelian.PrimaryUlm
public import PaperLib.NumberTheory.NumberField.CohenLenstra.Basic

/-!
# Prime-Family Posets of Rank-1 Finite Abelian $p$-Groups

Rank-1 finite abelian $p$-group classification, thresholdness and spectral uniqueness, `K_3`
non-surjectivity, and prime-family posets
(`PrimeFamilyGraphPoset`, `PrimeFamilyEigenPoset`, `PrimeFamilyShiftedPoset`, `WithBot`
variants) for Section 4 of Rameez Raja, *"Degenerations and order of graphs
realized by finite abelian groups"* (`Degenerations.tex`, `arXiv:2205.08795v2`), under standard
Lean axioms inside `namespace Papers.arxiv_2205_08795`.
-/

public section

namespace Papers.arxiv_2205_08795

open scoped Papers.arxiv_2205_08795 BigOperators Polynomial

/-! ### 1. Rank-1 Finite Abelian $p$-Group Classification & Thresholdness -/

section RankOneClassification

/-- Every finite abelian $p$-group `G` with `pRank G p ≤ 1` is additively isomorphic to
`ZMod (p ^ k)` for some `k : ℕ`, with `1 ≤ k` whenever `pRank G p = 1`. -/
theorem exists_zmod_prime_pow_addEquiv_of_pRank_le_one {p : ℕ} (hp : p.Prime)
    {G : Type*} [AddCommGroup G] [Finite G] (hP : IsAddPGroup p G)
    (hrank : AddCommGroup.pRank G p ≤ 1) :
    ∃ k : ℕ, (AddCommGroup.pRank G p = 1 → 1 ≤ k) ∧ Nonempty (G ≃+ ZMod (p ^ k)) := by
  obtain ⟨⟨n, lam⟩, ⟨e⟩, -⟩ :=
    PaperLib.AddCommGroup.existsUnique_partition_nonempty_addEquiv hp G hP
  have hpi : AddCommGroup.pRank (PaperLib.AddCommGroup.partitionAbelianPGroup p lam) p =
      (lam.parts.sort (· ≥ ·)).length := by
    have : ∀ i : Fin (lam.parts.sort (· ≥ ·)).length,
        NeZero (p ^ (lam.parts.sort (· ≥ ·)).get i) := fun i ↦ ⟨pow_ne_zero _ hp.ne_zero⟩
    rw [AddCommGroup.pRank_pi]
    have hterm : ∀ i : Fin (lam.parts.sort (· ≥ ·)).length,
        AddCommGroup.pRank (ZMod (p ^ (lam.parts.sort (· ≥ ·)).get i)) p = 1 := fun i ↦ by
      have hi := (Multiset.mem_sort (· ≥ ·)).mp (List.get_mem _ i)
      rw [AddCommGroup.pRank_zmod hp,
        ite_eq_left_iff.mpr fun h ↦ absurd (dvd_pow_self p (lam.parts_pos hi).ne') h]
    simp only [hterm, Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one]
  set L := lam.parts.sort (· ≥ ·)
  have hlen_le : L.length ≤ 1 := by rwa [AddCommGroup.pRank_congr e p, hpi] at hrank
  rcases Nat.eq_zero_or_pos L.length with h0 | hpos
  · refine ⟨0, fun h1 ↦ by
        rw [AddCommGroup.pRank_congr e p, hpi] at h1; change L.length = 1 at h1; omega, ?_⟩
    have hcard0 : Nat.card G = 1 := by
      rw [Nat.card_congr e.toEquiv, PaperLib.AddCommGroup.natCard_partitionAbelianPGroup hp lam,
        ← lam.parts_sum, ← Multiset.sort_eq lam.parts (· ≥ ·), Multiset.sum_coe]
      change p ^ L.sum = 1; rw [List.eq_nil_of_length_eq_zero h0, List.sum_nil, pow_zero]
    have : Subsingleton G := Finite.card_le_one_iff_subsingleton.mp hcard0.le
    have : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
    let e0 : G ≃ ZMod (p ^ 0) :=
      { toFun := fun _ ↦ 0, invFun := fun _ ↦ 0,
        left_inv := fun _ ↦ Subsingleton.elim _ _, right_inv := fun _ ↦ Subsingleton.elim _ _ }
    exact ⟨{ e0 with map_add' := fun _ _ ↦ Subsingleton.elim _ _ }⟩
  · have hlen1 : L.length = 1 := by omega
    let i₀ : Fin L.length := ⟨0, hpos⟩
    have hidx : ∀ i : Fin L.length, i = i₀ := fun i ↦
      Fin.ext (by have := i.isLt; change i.val < L.length at this; change i.val = 0; omega)
    let e1 : (∀ i : Fin L.length, ZMod (p ^ L.get i)) ≃+ ZMod (p ^ L.get i₀) :=
      { toFun := fun x ↦ x i₀
        invFun := fun z i ↦
          cast (congrArg (fun j : Fin L.length ↦ ZMod (p ^ L.get j)) (hidx i).symm) z
        left_inv := fun x ↦ funext fun i ↦ by cases hidx i; rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl }
    exact ⟨L.get i₀, fun _ ↦ lam.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp (List.get_mem L i₀)),
      ⟨e.trans e1⟩⟩

/-- Every finite abelian $p$-group `G` with `pRank G p = 1` is additively isomorphic to
`ZMod (p ^ k)` for some `1 ≤ k`. -/
theorem exists_pos_zmod_prime_pow_addEquiv_of_pRank_eq_one {p : ℕ} (hp : p.Prime)
    {G : Type*} [AddCommGroup G] [Finite G] (hP : IsAddPGroup p G)
    (hrank : AddCommGroup.pRank G p = 1) : ∃ k : ℕ, 1 ≤ k ∧ Nonempty (G ≃+ ZMod (p ^ k)) :=
  have ⟨k, hk, he⟩ := exists_zmod_prime_pow_addEquiv_of_pRank_le_one hp hP hrank.le
  ⟨k, hk hrank, he⟩

/-- `ZMod (p ^ k)` is an additive $p$-group for any prime `p`. -/
theorem isAddPGroup_zmod_prime_pow {p k : ℕ} (hp : p.Prime) : IsAddPGroup p (ZMod (p ^ k)) :=
  have : NeZero p := ⟨hp.ne_zero⟩; IsAddPGroup.of_card (Nat.card_zmod (p ^ k))

/-- For prime `p` and `1 ≤ k`, `pRank (ZMod (p ^ k)) p = 1`. -/
theorem pRank_zmod_prime_pow_eq_one {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    AddCommGroup.pRank (ZMod (p ^ k)) p = 1 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [AddCommGroup.pRank_zmod hp, ite_eq_left_iff.mpr fun h ↦ absurd (dvd_pow_self p (by omega)) h]

/-- For prime `p` and any `k : ℕ`, `pRank (ZMod (p ^ k)) p ≤ 1`. -/
theorem pRank_zmod_prime_pow_le_one {p k : ℕ} (hp : p.Prime) :
    AddCommGroup.pRank (ZMod (p ^ k)) p ≤ 1 := by
  have : NeZero p := ⟨hp.ne_zero⟩; rw [AddCommGroup.pRank_zmod hp]; split_ifs <;> omega

private theorem eq_and_eq_of_pow_eq {p₁ p₂ k₁ k₂ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    (hk₁ : 1 ≤ k₁) (h : p₁ ^ k₁ = p₂ ^ k₂) : p₁ = p₂ ∧ k₁ = k₂ := by
  have hp_eq : p₁ = p₂ := (Nat.prime_dvd_prime_iff_eq hp₁ hp₂).mp
    (hp₁.dvd_of_dvd_pow (h ▸ dvd_pow_self p₁ (by omega)))
  subst hp_eq; exact ⟨rfl, Nat.pow_right_injective hp₁.two_le h⟩

/-- Non-trivial cyclic prime-power groups `ZMod (p₁ ^ k₁)` and `ZMod (p₂ ^ k₂)` (`k₁, k₂ ≥ 1`)
are additively isomorphic only when `p₁ = p₂` and `k₁ = k₂`. -/
theorem eq_and_eq_of_zmod_prime_pow_addEquiv {p₁ p₂ k₁ k₂ : ℕ} (hp₁ : p₁.Prime)
    (hp₂ : p₂.Prime) (hk₁ : 1 ≤ k₁) (_hk₂ : 1 ≤ k₂)
    (h : Nonempty (ZMod (p₁ ^ k₁) ≃+ ZMod (p₂ ^ k₂))) : p₁ = p₂ ∧ k₁ = k₂ := by
  obtain ⟨e⟩ := h; have : NeZero p₁ := ⟨hp₁.ne_zero⟩; have : NeZero p₂ := ⟨hp₂.ne_zero⟩
  exact eq_and_eq_of_pow_eq hp₁ hp₂ hk₁
    (by rw [← Nat.card_zmod (p₁ ^ k₁), ← Nat.card_zmod (p₂ ^ k₂), Nat.card_congr e.toEquiv])

/-- A rank-1 finite abelian $p$-group determines a unique exponent `k ≥ 1` with `G ≃+ ZMod (p ^ k)`.
-/
theorem existsUnique_prime_pow_of_pRank_eq_one {p : ℕ} (hp : p.Prime)
    {G : Type*} [AddCommGroup G] [Finite G] (hP : IsAddPGroup p G)
    (hrank : AddCommGroup.pRank G p = 1) : ∃! k : ℕ, 1 ≤ k ∧ Nonempty (G ≃+ ZMod (p ^ k)) := by
  obtain ⟨k, hk, ⟨e⟩⟩ := exists_pos_zmod_prime_pow_addEquiv_of_pRank_eq_one hp hP hrank
  exact ⟨k, ⟨hk, ⟨e⟩⟩, fun l ⟨hl, ⟨el⟩⟩ ↦
    (eq_and_eq_of_zmod_prime_pow_addEquiv hp hp hl hk ⟨el.symm.trans e⟩).2⟩

/-- Theorem: the group-annihilator graph of any finite abelian $p$-group of
$p$-rank at most `1` is a threshold graph. -/
theorem isThresholdGraph_groupAnnihilatorGraph_of_pRank_le_one {p : ℕ} (hp : p.Prime)
    (G : Type*) [AddCommGroup G] [Finite G] (hP : IsAddPGroup p G)
    (hrank : AddCommGroup.pRank G p ≤ 1) : (groupAnnihilatorGraph G).IsThresholdGraph :=
  have ⟨_, _, ⟨e⟩⟩ := exists_zmod_prime_pow_addEquiv_of_pRank_le_one hp hP hrank
  isThresholdGraph_groupAnnihilatorGraph_of_addEquiv_zmod hp e

/-- Theorem: the group-annihilator graph of any finite abelian $p$-group of
$p$-rank `1` is a threshold graph. -/
theorem isThresholdGraph_groupAnnihilatorGraph_of_pRank_eq_one {p : ℕ} (hp : p.Prime)
    (G : Type*) [AddCommGroup G] [Finite G] (hP : IsAddPGroup p G)
    (hrank : AddCommGroup.pRank G p = 1) : (groupAnnihilatorGraph G).IsThresholdGraph :=
  isThresholdGraph_groupAnnihilatorGraph_of_pRank_le_one hp G hP hrank.le

/-- Canonical additive isomorphism `AddCommGroup.partitionAbelianPGroup p lam ≃+
PartitionAbelianPGroup p lam`. -/
def partitionAbelianPGroupEquiv (p : ℕ) {n : ℕ} (lam : n.Partition) :
    PaperLib.AddCommGroup.partitionAbelianPGroup p lam ≃+ PartitionAbelianPGroup p lam :=
  let eIdx : Fin (lam.parts.sort (· ≥ ·)).length ≃
      Fin ((YoungDiagram.ofPartition lam).colLen 0) :=
    finCongr (by rw [Multiset.length_sort, YoungDiagram.colLen_zero_ofPartition])
  let hexp (i : Fin (lam.parts.sort (· ≥ ·)).length) :
      (lam.parts.sort (· ≥ ·)).get i = (YoungDiagram.ofPartition lam).rowLen (eIdx i) := by
    rw [YoungDiagram.rowLen_ofPartition]
    change (lam.parts.sort (· ≥ ·)).get i = (lam.parts.sort (· ≥ ·)).getD i.val 0
    rw [List.getD_eq_getElem _ _ i.isLt]; rfl
  let eRight := AddEquiv.piCongrRight fun i : Fin (lam.parts.sort (· ≥ ·)).length ↦
    (ZMod.ringEquivCongr (congrArg (p ^ ·) (hexp i))).toAddEquiv
  let eLeftInv : PartitionAbelianPGroup p lam ≃+ ∀ i : Fin (lam.parts.sort (· ≥ ·)).length,
      ZMod (p ^ (YoungDiagram.ofPartition lam).rowLen (eIdx i)) :=
    { toEquiv := (Equiv.piCongrLeft (fun j : Fin ((YoungDiagram.ofPartition lam).colLen 0) ↦
        ZMod (p ^ (YoungDiagram.ofPartition lam).rowLen j.val)) eIdx).symm
      map_add' := fun _ _ ↦ funext fun _ ↦ rfl }
  eRight.trans eLeftInv.symm

end RankOneClassification

/-! ### 2. Spectral Uniqueness and `K_3` Non-Surjectivity -/

section SpectralUniqueness

private theorem rowLens_eq_of_forall_rowLen {μ : YoungDiagram} {L : List ℕ}
    (hpos : ∀ x ∈ L, 0 < x) (hsorted : L.SortedGE) (h : ∀ i : ℕ, μ.rowLen i = L.getD i 0) :
    μ.rowLens = L := by
  have heq : μ = YoungDiagram.ofRowLens L hsorted := by
    ext ⟨i, j⟩
    rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen, h i, YoungDiagram.mem_cells,
      YoungDiagram.mem_ofRowLens]
    by_cases hi : i < L.length
    · dsimp only; rw [List.getD_eq_getElem _ _ hi]; simp [hi]
    · dsimp only; rw [List.getD_eq_default _ 0 (not_lt.mp hi)]; simp [hi]
  rw [heq, YoungDiagram.rowLens_ofRowLens_eq_self hpos]

/-- For every prime `p` and `k ≥ 1`, `p ^ k` is the largest Laplacian eigenvalue of
`Γ(ℤ/p^kℤ)` (including `(p, k) ∈ {(2, 1), (2, 2)}`). -/
theorem max_spectrum_lapMatrix_groupAnnihilatorGraph {p k : ℕ} [NeZero p] (hp : p.Prime)
    (hk : 1 ≤ k) :
    ((p ^ k : ℕ) : ℝ) ∈ spectrum ℝ ((groupAnnihilatorGraph (ZMod (p ^ k))).lapMatrix ℝ) ∧
      ∀ x ∈ spectrum ℝ ((groupAnnihilatorGraph (ZMod (p ^ k))).lapMatrix ℝ),
        x ≤ ((p ^ k : ℕ) : ℝ) := by
  have hspec := spectrum_lapMatrix_of_isThresholdGraph
    (isThresholdGraph_groupAnnihilatorGraph (p := p) (k := k) hp)
  set D := (degreeDiagram (groupAnnihilatorGraph (ZMod (p ^ k)))).transpose
  have hcard := card_eq_rowLen_zero_degreeDiagram_add_one
    (isThresholdGraph_groupAnnihilatorGraph (p := p) (k := k) hp)
    (connected_groupAnnihilatorGraph (ZMod (p ^ k)))
  have hpk2 : 2 ≤ p ^ k :=
    hp.two_le.trans ((pow_one p).symm.le.trans (Nat.pow_le_pow_right hp.pos hk))
  have h0_lt : 0 < D.rowLens.length := by
    rw [YoungDiagram.length_rowLens, YoungDiagram.colLen_transpose, ZMod.card] at *; omega
  have hmem0 : p ^ k ∈ D.rowLens := (by
      rw [YoungDiagram.get_rowLens (h := h0_lt)]
      exact rowLen_zero_transpose_degreeDiagram_groupAnnihilatorGraph hp hk :
    D.rowLens[0]'h0_lt = p ^ k) ▸ List.getElem_mem h0_lt
  refine ⟨hspec ▸ Set.mem_union_right _ ⟨p ^ k, hmem0, rfl⟩, fun x hx ↦ ?_⟩
  rw [hspec] at hx; rcases hx with rfl | ⟨d, hd, rfl⟩; · exact Nat.cast_nonneg _
  · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hd; rw [YoungDiagram.get_rowLens (h := hj)]
    exact_mod_cast (D.rowLen_anti 0 j (Nat.zero_le j)).trans_eq
      (rowLen_zero_transpose_degreeDiagram_groupAnnihilatorGraph hp hk)

/-- Equal nonzero Laplacian spectra on `Γ(ℤ/p₁^k₁ℤ)` and `Γ(ℤ/p₂^k₂ℤ)` (`k₁, k₂ ≥ 1`) force
`p₁ = p₂` and `k₁ = k₂`. -/
theorem eq_and_eq_of_spectrum_lapMatrix_eq {p₁ p₂ k₁ k₂ : ℕ} [NeZero p₁] [NeZero p₂]
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    (h : spectrum ℝ ((groupAnnihilatorGraph (ZMod (p₁ ^ k₁))).lapMatrix ℝ) \ {0} =
      spectrum ℝ ((groupAnnihilatorGraph (ZMod (p₂ ^ k₂))).lapMatrix ℝ) \ {0}) :
    p₁ = p₂ ∧ k₁ = k₂ := by
  obtain ⟨hmem₁, hmax₁⟩ := max_spectrum_lapMatrix_groupAnnihilatorGraph hp₁ hk₁
  obtain ⟨hmem₂, hmax₂⟩ := max_spectrum_lapMatrix_groupAnnihilatorGraph hp₂ hk₂
  have hle₁ : p₁ ^ k₁ ≤ p₂ ^ k₂ := Nat.cast_le (α := ℝ).mp <| hmax₂ _
    (h ▸ Set.mem_sdiff_singleton.mpr ⟨hmem₁, (Nat.cast_pos.mpr (Nat.pow_pos hp₁.pos)).ne'⟩).1
  have hle₂ : p₂ ^ k₂ ≤ p₁ ^ k₁ := Nat.cast_le (α := ℝ).mp <| hmax₁ _
    (h.symm ▸ Set.mem_sdiff_singleton.mpr ⟨hmem₂, (Nat.cast_pos.mpr (Nat.pow_pos hp₂.pos)).ne'⟩).1
  exact eq_and_eq_of_pow_eq hp₁ hp₂ hk₁ (le_antisymm hle₁ hle₂)

/-- Theorem: two rank-1 finite abelian $p$-groups whose group-annihilator
graphs have the same nonzero Laplacian spectrum are additively isomorphic. -/
theorem nonempty_addEquiv_of_pRank_eq_one_of_spectrum_eq {p₁ p₂ : ℕ} (hp₁ : p₁.Prime)
    (hp₂ : p₂.Prime) {G₁ G₂ : Type*} [AddCommGroup G₁] [Fintype G₁] [DecidableEq G₁]
    [AddCommGroup G₂] [Fintype G₂] [DecidableEq G₂]
    [DecidableRel (groupAnnihilatorGraph G₁).Adj]
    [DecidableRel (groupAnnihilatorGraph G₂).Adj]
    (hP₁ : IsAddPGroup p₁ G₁) (hP₂ : IsAddPGroup p₂ G₂)
    (hr₁ : AddCommGroup.pRank G₁ p₁ = 1) (hr₂ : AddCommGroup.pRank G₂ p₂ = 1)
    (hspec : spectrum ℝ ((groupAnnihilatorGraph G₁).lapMatrix ℝ) \ {0} =
      spectrum ℝ ((groupAnnihilatorGraph G₂).lapMatrix ℝ) \ {0}) : Nonempty (G₁ ≃+ G₂) := by
  have : NeZero p₁ := ⟨hp₁.ne_zero⟩; have : NeZero p₂ := ⟨hp₂.ne_zero⟩
  obtain ⟨k₁, hk₁, ⟨e₁⟩⟩ := exists_pos_zmod_prime_pow_addEquiv_of_pRank_eq_one hp₁ hP₁ hr₁
  obtain ⟨k₂, hk₂, ⟨e₂⟩⟩ := exists_pos_zmod_prime_pow_addEquiv_of_pRank_eq_one hp₂ hP₂ hr₂
  rw [spectrum_lapMatrix_congr_iso (toGroupAnnihilatorGraphIso e₁),
    spectrum_lapMatrix_congr_iso (toGroupAnnihilatorGraphIso e₂)] at hspec
  obtain ⟨rfl, rfl⟩ := eq_and_eq_of_spectrum_lapMatrix_eq hp₁ hp₂ hk₁ hk₂ hspec
  exact ⟨e₁.trans e₂.symm⟩

/-- Variant of `\label{thm4}` via transposed degree diagrams: equal transposed degree diagrams
for rank-1 finite abelian $p$-groups force an additive group isomorphism. -/
theorem nonempty_addEquiv_of_pRank_eq_one_of_degreeDiagram_eq {p₁ p₂ : ℕ} (hp₁ : p₁.Prime)
    (hp₂ : p₂.Prime) {G₁ G₂ : Type*} [AddCommGroup G₁] [Fintype G₁] [AddCommGroup G₂] [Fintype G₂]
    [DecidableRel (groupAnnihilatorGraph G₁).Adj]
    [DecidableRel (groupAnnihilatorGraph G₂).Adj]
    (hP₁ : IsAddPGroup p₁ G₁) (hP₂ : IsAddPGroup p₂ G₂)
    (hr₁ : AddCommGroup.pRank G₁ p₁ = 1) (hr₂ : AddCommGroup.pRank G₂ p₂ = 1)
    (hdeg : (degreeDiagram (groupAnnihilatorGraph G₁)).transpose =
      (degreeDiagram (groupAnnihilatorGraph G₂)).transpose) : Nonempty (G₁ ≃+ G₂) := by
  have : NeZero p₁ := ⟨hp₁.ne_zero⟩; have : NeZero p₂ := ⟨hp₂.ne_zero⟩
  obtain ⟨k₁, hk₁, ⟨e₁⟩⟩ := exists_pos_zmod_prime_pow_addEquiv_of_pRank_eq_one hp₁ hP₁ hr₁
  obtain ⟨k₂, hk₂, ⟨e₂⟩⟩ := exists_pos_zmod_prime_pow_addEquiv_of_pRank_eq_one hp₂ hP₂ hr₂
  rw [degreeDiagram_congr_iso (toGroupAnnihilatorGraphIso e₁),
    degreeDiagram_congr_iso (toGroupAnnihilatorGraphIso e₂)] at hdeg
  have hrow0 := congrArg (fun μ : YoungDiagram ↦ μ.rowLen 0) hdeg
  rw [rowLen_zero_transpose_degreeDiagram_groupAnnihilatorGraph hp₁ hk₁,
    rowLen_zero_transpose_degreeDiagram_groupAnnihilatorGraph hp₂ hk₂] at hrow0
  obtain ⟨rfl, rfl⟩ := eq_and_eq_of_pow_eq hp₁ hp₂ hk₁ hrow0; exact ⟨e₁.trans e₂.symm⟩

private theorem rowLens_transpose_triangle :
    (degreeDiagram (⊤ : SimpleGraph (Fin 3))).transpose.rowLens = [3, 3] :=
  rowLens_eq_of_forall_rowLen (by decide) (by decide) fun j ↦ by
    rw [YoungDiagram.rowLen_transpose, colLen_degreeDiagram]
    have hdeg (v : Fin 3) : (⊤ : SimpleGraph (Fin 3)).degree v = 2 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, show (⊤ : SimpleGraph (Fin 3)).neighborFinset
        v = Finset.univ.erase v by ext w; simp [ne_comm], Finset.card_erase_of_mem (by simp)]
      decide
    simp_rw [hdeg]; rcases j with _ | _ | j <;> simp

/-- Threshold eigenvalue diagram `(3, 3)` realized by `K_3 = ⊤ : SimpleGraph (Fin 3)`. -/
def triangleEigenDiagram : ThresholdEigenDiagram :=
  ThresholdEigenDiagram.mk (degreeDiagram (⊤ : SimpleGraph (Fin 3))).transpose
    (isThresholdEigenPartition_transpose_degreeDiagram SimpleGraph.isThresholdGraph_top)

/-- Definitional equality for `triangleEigenDiagram`. -/
theorem triangleEigenDiagram_def :
    triangleEigenDiagram =
      ThresholdEigenDiagram.mk (degreeDiagram (⊤ : SimpleGraph (Fin 3))).transpose
        (isThresholdEigenPartition_transpose_degreeDiagram SimpleGraph.isThresholdGraph_top) :=
  (rfl)

/-- Row lengths of `triangleEigenDiagram` are `[3, 3]`. -/
theorem rowLens_triangleEigenDiagram : triangleEigenDiagram.val.rowLens = [3, 3] := by
  rw [triangleEigenDiagram_def, ThresholdEigenDiagram.val_mk]; exact rowLens_transpose_triangle

/-- Non-surjectivity onto threshold eigenvalue partitions: `triangleEigenDiagram = (3, 3)` is not
realized by `Γ(ℤ/p^kℤ)` for any prime `p` and `k ≥ 1`. -/
theorem not_realized_triangleEigenDiagram :
    ∀ p k : ℕ, p.Prime → 1 ≤ k → ∀ [NeZero p],
      (degreeDiagram (groupAnnihilatorGraph (ZMod (p ^ k)))).transpose ≠
        triangleEigenDiagram.val := by
  intro p k hp hk _ heq
  have hr0 := congrArg (fun μ : YoungDiagram ↦ μ.rowLen 0) heq
  rw [rowLen_zero_transpose_degreeDiagram_groupAnnihilatorGraph hp hk,
    ← YoungDiagram.getD_rowLens triangleEigenDiagram.val 0, rowLens_triangleEigenDiagram] at hr0
  obtain ⟨rfl, rfl⟩ := eq_and_eq_of_pow_eq hp Nat.prime_three hk (hr0.trans (pow_one 3).symm)
  have hr1 := congrArg (fun μ : YoungDiagram ↦ μ.rowLen 1) heq
  rw [← YoungDiagram.getD_rowLens triangleEigenDiagram.val 1, rowLens_triangleEigenDiagram,
    YoungDiagram.rowLen_transpose, colLen_degreeDiagram] at hr1
  have hle := Finset.card_le_card (s := Finset.univ.filter fun v : ZMod (3 ^ 1) ↦
      2 ≤ (groupAnnihilatorGraph (ZMod (3 ^ 1))).degree v) (t := {0}) fun v hv ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hv ⊢
    by_contra hv0
    have hexp : cyclicOrbitExp 3 1 v = 0 := by
      have := (cyclicOrbitExp_lt_iff_ne_zero Nat.prime_three).mpr hv0; omega
    have := degree_groupAnnihilatorGraph_of_lt Nat.prime_three
      (hexp ▸ mem_cyclicOrbit_cyclicOrbitExp Nat.prime_three v) (by omega)
    omega
  rw [Finset.card_singleton] at hle
  change (Finset.univ.filter fun v : ZMod (3 ^ 1) ↦
    2 ≤ (groupAnnihilatorGraph (ZMod (3 ^ 1))).degree v).card = 3 at hr1; omega

/-- Non-surjectivity of nonzero Laplacian spectra: the nonzero spectrum `{3}` of `K_3` never
coincides with `spectrum ℝ ((Γ(ℤ/p^kℤ)).lapMatrix ℝ) \ {0}`. -/
theorem spectrum_triangleGraph_ne_groupAnnihilatorGraph :
    ∀ p k : ℕ, p.Prime → 1 ≤ k → ∀ [NeZero p],
      spectrum ℝ ((⊤ : SimpleGraph (Fin 3)).lapMatrix ℝ) \ {0} ≠
        spectrum ℝ ((groupAnnihilatorGraph (ZMod (p ^ k))).lapMatrix ℝ) \ {0} := by
  intro p k hp hk _ heq
  have htri : spectrum ℝ ((⊤ : SimpleGraph (Fin 3)).lapMatrix ℝ) \ {0} = {(3 : ℝ)} := by
    rw [spectrum_lapMatrix_of_isThresholdGraph SimpleGraph.isThresholdGraph_top,
      rowLens_transpose_triangle]
    ext x; simp only [Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq,
      List.mem_cons, List.not_mem_nil, or_false]
    refine ⟨?_, by rintro rfl; exact ⟨Or.inr ⟨3, Or.inl rfl, by norm_num⟩, by norm_num⟩⟩
    rintro ⟨rfl | ⟨d, rfl | rfl, rfl⟩, hx0⟩ <;> [exact absurd rfl hx0; norm_num; norm_num]
  rw [htri] at heq; obtain ⟨hmem, -⟩ := max_spectrum_lapMatrix_groupAnnihilatorGraph hp hk
  have hmem' : ((p ^ k : ℕ) : ℝ) ∈ ({(3 : ℝ)} : Set ℝ) :=
    heq.symm ▸ Set.mem_sdiff_singleton.mpr ⟨hmem, (Nat.cast_pos.mpr (Nat.pow_pos hp.pos)).ne'⟩
  have hpk3 : p ^ k = 3 := Nat.cast_injective (Set.mem_singleton_iff.mp hmem')
  obtain ⟨rfl, rfl⟩ := eq_and_eq_of_pow_eq hp Nat.prime_three hk (hpk3.trans (pow_one 3).symm)
  have h1_mem : (1 : ℝ) ∈ spectrum ℝ ((groupAnnihilatorGraph (ZMod (3 ^ 1))).lapMatrix ℝ) \ {0} :=
    (spectrum_lapMatrix_groupAnnihilatorGraph (p := 3) (k := 1) Nat.prime_three le_rfl
      (Or.inl (by omega))) ▸ ⟨Set.mem_insert_of_mem 0 ⟨0, by simp, by norm_num⟩, one_ne_zero⟩
  have h1_eq : (1 : ℝ) = 3 := Set.mem_singleton_iff.mp (heq ▸ h1_mem); norm_num at h1_eq

/-- Literal refutation of Theorem 11 (`\label{thm4}`, `Degenerations.tex`, lines 543–544):
the threshold eigenvalue partition `triangleEigenDiagram` (`(3, 3)`) is not realized as the
nonzero Laplacian spectrum of `Γ(G)` for any prime `p` and rank-1 finite abelian $p$-group `G`. -/
theorem not_thm4_exists_rankOneGroup_of_thresholdEigenPartition :
    ¬ (∀ π : ThresholdEigenDiagram,
      ∃ (p : ℕ) (_ : p.Prime) (G : Type) (_ : AddCommGroup G) (_ : Fintype G)
        (_ : DecidableEq G) (_ : DecidableRel (groupAnnihilatorGraph G).Adj),
        IsAddPGroup p G ∧ AddCommGroup.pRank G p = 1 ∧
        spectrum ℝ ((groupAnnihilatorGraph G).lapMatrix ℝ) \ {0} =
          {(d : ℝ) | d ∈ π.val.rowLens}) := by
  intro hall
  obtain ⟨p, hp, G, _, _, _, _, hP, hr, hspec⟩ := hall triangleEigenDiagram
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨k, hk, ⟨e⟩⟩ := exists_pos_zmod_prime_pow_addEquiv_of_pRank_eq_one hp hP hr
  have htri : spectrum ℝ ((⊤ : SimpleGraph (Fin 3)).lapMatrix ℝ) \ {0} =
      {(d : ℝ) | d ∈ triangleEigenDiagram.val.rowLens} := by
    rw [spectrum_lapMatrix_of_isThresholdGraph SimpleGraph.isThresholdGraph_top,
      triangleEigenDiagram_def, ThresholdEigenDiagram.val_mk]
    ext x
    simp only [Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    refine ⟨fun ⟨hx, hx0⟩ ↦ hx.elim (fun h0 ↦ absurd h0 hx0) id, fun hx ↦ ⟨Or.inr hx, ?_⟩⟩
    obtain ⟨d, hd, rfl⟩ := hx
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hd
    rw [YoungDiagram.get_rowLens (h := hj)]
    have hj' : j < (degreeDiagram (⊤ : SimpleGraph (Fin 3))).transpose.colLen 0 := by
      rwa [← YoungDiagram.length_rowLens]
    have hpos : 0 < (degreeDiagram (⊤ : SimpleGraph (Fin 3))).transpose.rowLen j :=
      YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hj')
    exact Nat.cast_ne_zero.mpr hpos.ne'
  rw [← htri, spectrum_lapMatrix_congr_iso (toGroupAnnihilatorGraphIso e)] at hspec
  exact spectrum_triangleGraph_ne_groupAnnihilatorGraph p k hp hk hspec.symm

end SpectralUniqueness

/-! ### 3. Prime-Family Posets -/

section PrimeFamilyPosets

variable {P : Set ℕ}

/-- Subposet of `ConnThresholdIso` realized by `ZMod (p ^ k)` (`p ∈ P`, `p` prime, `1 ≤ k`). -/
@[expose] def PrimeFamilyGraphPoset (P : Set ℕ) : Type :=
  { x : ConnThresholdIso //
    ∃ (p k : ℕ), p ∈ P ∧ ∃ hp : p.Prime, 1 ≤ k ∧ have : NeZero p := ⟨hp.ne_zero⟩
      x = toConnThresholdIso (groupAnnihilatorGraph (ZMod (p ^ k)))
        (connected_groupAnnihilatorGraph _) (isThresholdGraph_groupAnnihilatorGraph hp) }

/-- Subposet of `ThresholdEigenDiagram` realized by `ZMod (p ^ k)` (`p ∈ P`, `p` prime, `1 ≤ k`).
-/
@[expose] def PrimeFamilyEigenPoset (P : Set ℕ) : Type :=
  { π : ThresholdEigenDiagram //
    ∃ (p k : ℕ), p ∈ P ∧ ∃ hp : p.Prime, 1 ≤ k ∧ have : NeZero p := ⟨hp.ne_zero⟩
      π.val = (degreeDiagram (groupAnnihilatorGraph (ZMod (p ^ k)))).transpose }

/-- Subposet of `ShiftedYoungDiagram` realized by `ZMod (p ^ k)` (`p ∈ P`, `p` prime, `1 ≤ k`).
-/
@[expose] def PrimeFamilyShiftedPoset (P : Set ℕ) : Type :=
  { S : ShiftedYoungDiagram //
    ∃ (p k : ℕ), p ∈ P ∧ ∃ hp : p.Prime, 1 ≤ k ∧ have : NeZero p := ⟨hp.ne_zero⟩
      S = toShifted (degreeDiagram (groupAnnihilatorGraph (ZMod (p ^ k)))).transpose }

/-- Prime-family graph poset `PrimeFamilyGraphPoset P` adjoined with `⊥ = K_1`. -/
@[expose] def PrimeFamilyGraphPosetWithBot (P : Set ℕ) : Type :=
  { x : ConnThresholdIso //
    x = ⊥ ∨ ∃ (p k : ℕ), p ∈ P ∧ ∃ hp : p.Prime, 1 ≤ k ∧ have : NeZero p := ⟨hp.ne_zero⟩
      x = toConnThresholdIso (groupAnnihilatorGraph (ZMod (p ^ k)))
        (connected_groupAnnihilatorGraph _) (isThresholdGraph_groupAnnihilatorGraph hp) }

/-- Prime-family threshold eigenvalue poset `PrimeFamilyEigenPoset P` adjoined with `⊥`. -/
@[expose] def PrimeFamilyEigenPosetWithBot (P : Set ℕ) : Type :=
  { π : ThresholdEigenDiagram //
    π = ⊥ ∨ ∃ (p k : ℕ), p ∈ P ∧ ∃ hp : p.Prime, 1 ≤ k ∧ have : NeZero p := ⟨hp.ne_zero⟩
      π.val = (degreeDiagram (groupAnnihilatorGraph (ZMod (p ^ k)))).transpose }

private noncomputable def eigenOfPrimePow (p k : ℕ) (hp : p.Prime) [NeZero p] :
    ThresholdEigenDiagram :=
  ThresholdEigenDiagram.mk (degreeDiagram (groupAnnihilatorGraph (ZMod (p ^ k)))).transpose
    (isThresholdEigenPartition_transpose_degreeDiagram (isThresholdGraph_groupAnnihilatorGraph hp))

namespace PrimeFamilyGraphPoset
/-- Construct an element of `PrimeFamilyGraphPoset P`. -/
def mk (x : ConnThresholdIso)
    (h : ∃ (p k : ℕ), p ∈ P ∧ ∃ hp : p.Prime, 1 ≤ k ∧ have : NeZero p := ⟨hp.ne_zero⟩
      x = toConnThresholdIso (groupAnnihilatorGraph (ZMod (p ^ k)))
        (connected_groupAnnihilatorGraph _) (isThresholdGraph_groupAnnihilatorGraph hp)) :
    PrimeFamilyGraphPoset P := ⟨x, h⟩
/-- Underlying `ConnThresholdIso`. -/
def val (x : PrimeFamilyGraphPoset P) : ConnThresholdIso := x.1
/-- Coercion to `ConnThresholdIso`. -/
instance instCoeOut (P : Set ℕ) : CoeOut (PrimeFamilyGraphPoset P) ConnThresholdIso := ⟨val⟩
@[simp] theorem val_mk (x : ConnThresholdIso) (h) : (mk (P := P) x h).val = x := (rfl)
@[ext] theorem ext {x y : PrimeFamilyGraphPoset P} (h : x.val = y.val) : x = y := Subtype.ext h
/-- Partial order induced by `ConnThresholdIso`. -/
noncomputable instance instPartialOrder (P : Set ℕ) : PartialOrder (PrimeFamilyGraphPoset P) :=
  Subtype.partialOrder _
@[simp, grind =] theorem le_iff {x y : PrimeFamilyGraphPoset P} : x ≤ y ↔ x.val ≤ y.val := Iff.rfl
@[simp, grind =] theorem lt_iff {x y : PrimeFamilyGraphPoset P} : x < y ↔ x.val < y.val := Iff.rfl
/-- Decidable equality on `PrimeFamilyGraphPoset P`. -/
noncomputable instance instDecidableEq (P : Set ℕ) : DecidableEq (PrimeFamilyGraphPoset P) :=
  fun x y ↦ decidable_of_iff (x.val = y.val) PrimeFamilyGraphPoset.ext_iff.symm
/-- Decidable ordering on `PrimeFamilyGraphPoset P`. -/
noncomputable instance instDecidableLE (P : Set ℕ) : DecidableLE (PrimeFamilyGraphPoset P) :=
  fun x y ↦ decidable_of_iff (x.val ≤ y.val) le_iff.symm
/-- Decidable strict ordering on `PrimeFamilyGraphPoset P`. -/
noncomputable instance instDecidableLT (P : Set ℕ) : DecidableLT (PrimeFamilyGraphPoset P) :=
  fun x y ↦ decidable_of_iff (x.val < y.val) lt_iff.symm
/-- Locally finite order structure on `PrimeFamilyGraphPoset P`. -/
noncomputable instance instLocallyFiniteOrder (P : Set ℕ) :
    LocallyFiniteOrder (PrimeFamilyGraphPoset P) :=
  @Subtype.instLocallyFiniteOrder _ _ _ (Classical.decPred _) _
/-- Induced-subposet order embedding `PrimeFamilyGraphPoset P ↪o ConnThresholdIso`. -/
noncomputable def toConnThresholdIsoOrderEmbedding (P : Set ℕ) :
    PrimeFamilyGraphPoset P ↪o ConnThresholdIso := OrderEmbedding.ofMapLEIff val fun _ _ ↦ Iff.rfl
@[simp, grind =] theorem toConnThresholdIsoOrderEmbedding_apply (x : PrimeFamilyGraphPoset P) :
    toConnThresholdIsoOrderEmbedding P x = x.val := (rfl)
/-- Realization of `ZMod (p ^ k)` inside `PrimeFamilyGraphPoset P`. -/
noncomputable def ofPrimePow {p k : ℕ} (hpP : p ∈ P) (hp : p.Prime) (hk : 1 ≤ k) :
    PrimeFamilyGraphPoset P := have : NeZero p := ⟨hp.ne_zero⟩
  mk (toConnThresholdIso (groupAnnihilatorGraph (ZMod (p ^ k)))
      (connected_groupAnnihilatorGraph _) (isThresholdGraph_groupAnnihilatorGraph hp))
    ⟨p, k, hpP, hp, hk, rfl⟩
@[simp] theorem val_ofPrimePow {p k : ℕ} [NeZero p] (hpP : p ∈ P) (hp : p.Prime) (hk : 1 ≤ k) :
    (ofPrimePow hpP hp hk).val = toConnThresholdIso (groupAnnihilatorGraph (ZMod (p ^ k)))
      (connected_groupAnnihilatorGraph _) (isThresholdGraph_groupAnnihilatorGraph hp) := (rfl)
/-- Realization of a rank-1 finite abelian $p$-group `G` (`p ∈ P`) in
`PrimeFamilyGraphPoset P`. -/
noncomputable def ofRankOneGroup {p : ℕ} (hpP : p ∈ P) (hp : p.Prime) (G : Type*)
    [AddCommGroup G] [Finite G] (hP : IsAddPGroup p G) (hrank : AddCommGroup.pRank G p = 1) :
    PrimeFamilyGraphPoset P :=
  let _ : Fintype G := Fintype.ofFinite G; let _ : NeZero p := ⟨hp.ne_zero⟩
  let h := exists_pos_zmod_prime_pow_addEquiv_of_pRank_eq_one hp hP hrank
  mk (toConnThresholdIso (groupAnnihilatorGraph G) (connected_groupAnnihilatorGraph G)
      (isThresholdGraph_groupAnnihilatorGraph_of_pRank_eq_one hp G hP hrank))
    ⟨p, h.choose, hpP, hp, h.choose_spec.1,
      toConnThresholdIso_eq_iff.mpr ⟨toGroupAnnihilatorGraphIso h.choose_spec.2.some⟩⟩
@[simp] theorem val_ofRankOneGroup {p : ℕ} (hpP : p ∈ P) (hp : p.Prime) (G : Type*)
    [AddCommGroup G] [Finite G] (hP : IsAddPGroup p G) (hrank : AddCommGroup.pRank G p = 1) :
    have : Fintype G := Fintype.ofFinite G
    (ofRankOneGroup hpP hp G hP hrank).val = toConnThresholdIso (groupAnnihilatorGraph G)
      (connected_groupAnnihilatorGraph G)
      (isThresholdGraph_groupAnnihilatorGraph_of_pRank_eq_one hp G hP hrank) := (rfl)
/-- Theorem: subgraph containment coincides with eigenvalue-diagram containment. -/
theorem le_iff_thresholdEigen (x y : PrimeFamilyGraphPoset P) :
    x ≤ y ↔ ConnThresholdIso.orderIsoThresholdEigenDiagram x.val ≤
      ConnThresholdIso.orderIsoThresholdEigenDiagram y.val :=
  (ConnThresholdIso.orderIsoThresholdEigenDiagram.map_rel_iff).symm
/-- Subgraph containment coincides with shifted-diagram containment. -/
theorem le_iff_shifted (x y : PrimeFamilyGraphPoset P) :
    x ≤ y ↔ ConnThresholdIso.orderIsoShiftedYoungDiagram x.val ≤
      ConnThresholdIso.orderIsoShiftedYoungDiagram y.val :=
  (ConnThresholdIso.orderIsoShiftedYoungDiagram.map_rel_iff).symm
/-- Theorem on cyclic prime-power graphs: `≤` coincides with `SubgraphLE`. -/
theorem ofPrimePow_le_iff_subgraphLE {p₁ p₂ k₁ k₂ : ℕ} [NeZero p₁] [NeZero p₂]
    (hp₁P : p₁ ∈ P) (hp₁ : p₁.Prime) (hk₁ : 1 ≤ k₁) (hp₂P : p₂ ∈ P) (hp₂ : p₂.Prime)
    (hk₂ : 1 ≤ k₂) :
    ofPrimePow hp₁P hp₁ hk₁ ≤ ofPrimePow hp₂P hp₂ hk₂ ↔
      SubgraphLE (groupAnnihilatorGraph (ZMod (p₁ ^ k₁)))
        (groupAnnihilatorGraph (ZMod (p₂ ^ k₂))) := by
  rw [le_iff, val_ofPrimePow, val_ofPrimePow, toConnThresholdIso_le_iff]
/-- Theorem on cyclic prime-power graphs: `≤` coincides with transposed
degree-diagram containment. -/
theorem ofPrimePow_le_iff_transpose_le {p₁ p₂ k₁ k₂ : ℕ} [NeZero p₁] [NeZero p₂]
    (hp₁P : p₁ ∈ P) (hp₁ : p₁.Prime) (hk₁ : 1 ≤ k₁) (hp₂P : p₂ ∈ P) (hp₂ : p₂.Prime)
    (hk₂ : 1 ≤ k₂) :
    ofPrimePow hp₁P hp₁ hk₁ ≤ ofPrimePow hp₂P hp₂ hk₂ ↔
      (degreeDiagram (groupAnnihilatorGraph (ZMod (p₁ ^ k₁)))).transpose ≤
        (degreeDiagram (groupAnnihilatorGraph (ZMod (p₂ ^ k₂)))).transpose := by
  rw [le_iff_thresholdEigen, ThresholdEigenDiagram.le_iff, val_ofPrimePow, val_ofPrimePow,
    ConnThresholdIso.val_orderIsoThresholdEigenDiagram_toConnThresholdIso,
    ConnThresholdIso.val_orderIsoThresholdEigenDiagram_toConnThresholdIso]
/-- Order comparison in `PrimeFamilyGraphPoset P` implies vertex-cardinality comparison. -/
theorem card_verts_le_of_le {p₁ p₂ k₁ k₂ : ℕ} (hp₁P : p₁ ∈ P) (hp₁ : p₁.Prime) (hk₁ : 1 ≤ k₁)
    (hp₂P : p₂ ∈ P) (hp₂ : p₂.Prime) (hk₂ : 1 ≤ k₂)
    (hle : ofPrimePow hp₁P hp₁ hk₁ ≤ ofPrimePow hp₂P hp₂ hk₂) : p₁ ^ k₁ ≤ p₂ ^ k₂ := by
  have : NeZero p₁ := ⟨hp₁.ne_zero⟩; have : NeZero p₂ := ⟨hp₂.ne_zero⟩
  rw [ofPrimePow_le_iff_transpose_le, YoungDiagram.le_iff_forall_rowLen_le] at hle
  simpa [rowLen_zero_transpose_degreeDiagram_groupAnnihilatorGraph hp₁ hk₁,
    rowLen_zero_transpose_degreeDiagram_groupAnnihilatorGraph hp₂ hk₂] using hle 0
/-- The edge count of `Γ(ZMod (p ^ k))` is at least `p ^ k - 1`. -/
theorem pred_le_edgeCount_ofPrimePow {p k : ℕ} (hpP : p ∈ P) (hp : p.Prime) (hk : 1 ≤ k) :
    p ^ k - 1 ≤ (toConnThresholdIsoOrderEmbedding P (ofPrimePow hpP hp hk)).edgeCount := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [toConnThresholdIsoOrderEmbedding_apply, val_ofPrimePow,
    ConnThresholdIso.edgeCount_eq_card_orderIsoShiftedYoungDiagram,
    ConnThresholdIso.orderIsoShiftedYoungDiagram_toConnThresholdIso]
  set π := (degreeDiagram (groupAnnihilatorGraph (ZMod (p ^ k)))).transpose
  have hpk2 : 2 ≤ p ^ k :=
    hp.two_le.trans ((pow_one p).symm.le.trans (Nat.pow_le_pow_right hp.pos hk))
  have hcard := card_eq_rowLen_zero_degreeDiagram_add_one
    (isThresholdGraph_groupAnnihilatorGraph (p := p) (k := k) hp)
    (connected_groupAnnihilatorGraph (ZMod (p ^ k)))
  rw [ZMod.card] at hcard
  have hcol0 : 0 < π.colLen 0 := by
    change 0 < (degreeDiagram (groupAnnihilatorGraph (ZMod (p ^ k)))).transpose.colLen 0
    rw [YoungDiagram.colLen_transpose]; omega
  rw [← rowLen_zero_transpose_degreeDiagram_groupAnnihilatorGraph hp hk,
    ← rowLen_toShifted_eq_rowLen_sub (isThresholdEigenPartition_transpose_degreeDiagram
      (isThresholdGraph_groupAnnihilatorGraph hp)) (lt_diagramTrace_iff_lt_colLen.mpr hcol0),
    ShiftedYoungDiagram.rowLen_def, ShiftedYoungDiagram.card_eq_shape_card,
    (toShifted π).shape.rowLen_eq_card]
  exact Finset.card_le_card (Finset.filter_subset _ _)
end PrimeFamilyGraphPoset

namespace PrimeFamilyEigenPoset
/-- Construct an element of `PrimeFamilyEigenPoset P`. -/
def mk (π : ThresholdEigenDiagram)
    (h : ∃ (p k : ℕ), p ∈ P ∧ ∃ hp : p.Prime, 1 ≤ k ∧ have : NeZero p := ⟨hp.ne_zero⟩
      π.val = (degreeDiagram (groupAnnihilatorGraph (ZMod (p ^ k)))).transpose) :
    PrimeFamilyEigenPoset P := ⟨π, h⟩
/-- Underlying `ThresholdEigenDiagram`. -/
def val (π : PrimeFamilyEigenPoset P) : ThresholdEigenDiagram := π.1
/-- Coercion to `ThresholdEigenDiagram`. -/
instance instCoeOut (P : Set ℕ) : CoeOut (PrimeFamilyEigenPoset P) ThresholdEigenDiagram := ⟨val⟩
@[simp] theorem val_mk (π : ThresholdEigenDiagram) (h) : (mk (P := P) π h).val = π := (rfl)
@[ext] theorem ext {x y : PrimeFamilyEigenPoset P} (h : x.val = y.val) : x = y := Subtype.ext h
/-- Partial order induced by `ThresholdEigenDiagram`. -/
instance instPartialOrder (P : Set ℕ) : PartialOrder (PrimeFamilyEigenPoset P) :=
  Subtype.partialOrder _
@[simp, grind =] theorem le_iff {x y : PrimeFamilyEigenPoset P} : x ≤ y ↔ x.val ≤ y.val := Iff.rfl
@[simp, grind =] theorem lt_iff {x y : PrimeFamilyEigenPoset P} : x < y ↔ x.val < y.val := Iff.rfl
/-- Decidable equality on `PrimeFamilyEigenPoset P`. -/
instance instDecidableEq (P : Set ℕ) : DecidableEq (PrimeFamilyEigenPoset P) :=
  fun x y ↦ decidable_of_iff (x.val = y.val) PrimeFamilyEigenPoset.ext_iff.symm
/-- Decidable containment ordering on `PrimeFamilyEigenPoset P`. -/
instance instDecidableLE (P : Set ℕ) : DecidableLE (PrimeFamilyEigenPoset P) :=
  fun x y ↦ decidable_of_iff (x.val ≤ y.val) le_iff.symm
/-- Decidable strict containment ordering on `PrimeFamilyEigenPoset P`. -/
instance instDecidableLT (P : Set ℕ) : DecidableLT (PrimeFamilyEigenPoset P) :=
  fun x y ↦ decidable_of_iff (x.val < y.val) lt_iff.symm
/-- Locally finite order structure on `PrimeFamilyEigenPoset P`. -/
noncomputable instance instLocallyFiniteOrder (P : Set ℕ) :
    LocallyFiniteOrder (PrimeFamilyEigenPoset P) :=
  @Subtype.instLocallyFiniteOrder _ _ _ (Classical.decPred _) _
/-- Induced-subposet order embedding `PrimeFamilyEigenPoset P ↪o ThresholdEigenDiagram`. -/
def toThresholdEigenDiagramOrderEmbedding (P : Set ℕ) :
    PrimeFamilyEigenPoset P ↪o ThresholdEigenDiagram :=
  OrderEmbedding.ofMapLEIff val fun _ _ ↦ Iff.rfl
@[simp, grind =] theorem toThresholdEigenDiagramOrderEmbedding_apply
    (π : PrimeFamilyEigenPoset P) : toThresholdEigenDiagramOrderEmbedding P π = π.val := (rfl)
/-- Realization of `(degreeDiagram (Γ(ZMod (p ^ k)))).transpose` in `PrimeFamilyEigenPoset P`.
-/
noncomputable def ofPrimePow {p k : ℕ} (hpP : p ∈ P) (hp : p.Prime) (hk : 1 ≤ k) :
    PrimeFamilyEigenPoset P := have : NeZero p := ⟨hp.ne_zero⟩
  mk (eigenOfPrimePow p k hp) ⟨p, k, hpP, hp, hk, ThresholdEigenDiagram.val_mk _ _⟩
@[simp] theorem val_ofPrimePow {p k : ℕ} [NeZero p] (hpP : p ∈ P) (hp : p.Prime) (hk : 1 ≤ k) :
    (ofPrimePow hpP hp hk).val = ThresholdEigenDiagram.mk
      (degreeDiagram (groupAnnihilatorGraph (ZMod (p ^ k)))).transpose
      (isThresholdEigenPartition_transpose_degreeDiagram
        (isThresholdGraph_groupAnnihilatorGraph hp)) := (rfl)
end PrimeFamilyEigenPoset

namespace PrimeFamilyShiftedPoset
/-- Construct an element of `PrimeFamilyShiftedPoset P`. -/
def mk (S : ShiftedYoungDiagram)
    (h : ∃ (p k : ℕ), p ∈ P ∧ ∃ hp : p.Prime, 1 ≤ k ∧ have : NeZero p := ⟨hp.ne_zero⟩
      S = toShifted (degreeDiagram (groupAnnihilatorGraph (ZMod (p ^ k)))).transpose) :
    PrimeFamilyShiftedPoset P := ⟨S, h⟩
/-- Underlying `ShiftedYoungDiagram`. -/
def val (S : PrimeFamilyShiftedPoset P) : ShiftedYoungDiagram := S.1
/-- Coercion to `ShiftedYoungDiagram`. -/
instance instCoeOut (P : Set ℕ) : CoeOut (PrimeFamilyShiftedPoset P) ShiftedYoungDiagram := ⟨val⟩
@[simp] theorem val_mk (S : ShiftedYoungDiagram) (h) : (mk (P := P) S h).val = S := (rfl)
@[ext] theorem ext {x y : PrimeFamilyShiftedPoset P} (h : x.val = y.val) : x = y := Subtype.ext h
/-- Partial order induced by `ShiftedYoungDiagram`. -/
instance instPartialOrder (P : Set ℕ) : PartialOrder (PrimeFamilyShiftedPoset P) :=
  Subtype.partialOrder _
@[simp, grind =] theorem le_iff {x y : PrimeFamilyShiftedPoset P} : x ≤ y ↔ x.val ≤ y.val := Iff.rfl
@[simp, grind =] theorem lt_iff {x y : PrimeFamilyShiftedPoset P} : x < y ↔ x.val < y.val := Iff.rfl
/-- Decidable equality on `PrimeFamilyShiftedPoset P`. -/
instance instDecidableEq (P : Set ℕ) : DecidableEq (PrimeFamilyShiftedPoset P) :=
  fun x y ↦ decidable_of_iff (x.val = y.val) PrimeFamilyShiftedPoset.ext_iff.symm
/-- Decidable containment ordering on `PrimeFamilyShiftedPoset P`. -/
instance instDecidableLE (P : Set ℕ) : DecidableLE (PrimeFamilyShiftedPoset P) :=
  fun x y ↦ decidable_of_iff (x.val ≤ y.val) le_iff.symm
/-- Decidable strict containment ordering on `PrimeFamilyShiftedPoset P`. -/
instance instDecidableLT (P : Set ℕ) : DecidableLT (PrimeFamilyShiftedPoset P) :=
  fun x y ↦ decidable_of_iff (x.val < y.val) lt_iff.symm
/-- Locally finite order structure on `PrimeFamilyShiftedPoset P`. -/
noncomputable instance instLocallyFiniteOrder (P : Set ℕ) :
    LocallyFiniteOrder (PrimeFamilyShiftedPoset P) :=
  @Subtype.instLocallyFiniteOrder _ _ _ (Classical.decPred _) _
/-- Induced-subposet order embedding `PrimeFamilyShiftedPoset P ↪o ShiftedYoungDiagram`. -/
def toShiftedYoungDiagramOrderEmbedding (P : Set ℕ) :
    PrimeFamilyShiftedPoset P ↪o ShiftedYoungDiagram :=
  OrderEmbedding.ofMapLEIff val fun _ _ ↦ Iff.rfl
@[simp, grind =] theorem toShiftedYoungDiagramOrderEmbedding_apply
    (S : PrimeFamilyShiftedPoset P) : toShiftedYoungDiagramOrderEmbedding P S = S.val := (rfl)
/-- Realization of `toShifted (degreeDiagram (Γ(ZMod (p ^ k)))).transpose` in
`PrimeFamilyShiftedPoset P`. -/
noncomputable def ofPrimePow {p k : ℕ} (hpP : p ∈ P) (hp : p.Prime) (hk : 1 ≤ k) :
    PrimeFamilyShiftedPoset P := have : NeZero p := ⟨hp.ne_zero⟩
  mk (toShifted (degreeDiagram (groupAnnihilatorGraph (ZMod (p ^ k)))).transpose)
    ⟨p, k, hpP, hp, hk, rfl⟩
@[simp] theorem val_ofPrimePow {p k : ℕ} [NeZero p] (hpP : p ∈ P) (hp : p.Prime) (hk : 1 ≤ k) :
    (ofPrimePow hpP hp hk).val =
      toShifted (degreeDiagram (groupAnnihilatorGraph (ZMod (p ^ k)))).transpose := (rfl)
end PrimeFamilyShiftedPoset

namespace PrimeFamilyGraphPosetWithBot
/-- Construct an element of `PrimeFamilyGraphPosetWithBot P`. -/
def mk (x : ConnThresholdIso)
    (h : x = ⊥ ∨ ∃ (p k : ℕ), p ∈ P ∧ ∃ hp : p.Prime, 1 ≤ k ∧ have : NeZero p := ⟨hp.ne_zero⟩
      x = toConnThresholdIso (groupAnnihilatorGraph (ZMod (p ^ k)))
        (connected_groupAnnihilatorGraph _) (isThresholdGraph_groupAnnihilatorGraph hp)) :
    PrimeFamilyGraphPosetWithBot P := ⟨x, h⟩
/-- Underlying `ConnThresholdIso`. -/
def val (x : PrimeFamilyGraphPosetWithBot P) : ConnThresholdIso := x.1
/-- Coercion to `ConnThresholdIso`. -/
instance instCoeOut (P : Set ℕ) :
    CoeOut (PrimeFamilyGraphPosetWithBot P) ConnThresholdIso := ⟨val⟩
@[simp] theorem val_mk (x : ConnThresholdIso) (h) : (mk (P := P) x h).val = x := (rfl)
theorem val_coe (x : PrimeFamilyGraphPosetWithBot P) : x.val = x.1 := (rfl)
@[ext] theorem ext {x y : PrimeFamilyGraphPosetWithBot P} (h : x.val = y.val) : x = y :=
  Subtype.ext h
/-- Partial order induced by `ConnThresholdIso`. -/
noncomputable instance instPartialOrder (P : Set ℕ) :
    PartialOrder (PrimeFamilyGraphPosetWithBot P) := Subtype.partialOrder _
@[simp, grind =] theorem le_iff {x y : PrimeFamilyGraphPosetWithBot P} : x ≤ y ↔ x.val ≤ y.val :=
  Iff.rfl
@[simp, grind =] theorem lt_iff {x y : PrimeFamilyGraphPosetWithBot P} : x < y ↔ x.val < y.val :=
  Iff.rfl
/-- Decidable equality on `PrimeFamilyGraphPosetWithBot P`. -/
noncomputable instance instDecidableEq (P : Set ℕ) : DecidableEq (PrimeFamilyGraphPosetWithBot P) :=
  fun x y ↦ decidable_of_iff (x.val = y.val) PrimeFamilyGraphPosetWithBot.ext_iff.symm
/-- Decidable ordering on `PrimeFamilyGraphPosetWithBot P`. -/
noncomputable instance instDecidableLE (P : Set ℕ) : DecidableLE (PrimeFamilyGraphPosetWithBot P) :=
  fun x y ↦ decidable_of_iff (x.val ≤ y.val) le_iff.symm
/-- Decidable strict ordering on `PrimeFamilyGraphPosetWithBot P`. -/
noncomputable instance instDecidableLT (P : Set ℕ) : DecidableLT (PrimeFamilyGraphPosetWithBot P) :=
  fun x y ↦ decidable_of_iff (x.val < y.val) lt_iff.symm
/-- Bottom element `⊥` of `PrimeFamilyGraphPosetWithBot P`. -/
noncomputable instance instOrderBot (P : Set ℕ) : OrderBot (PrimeFamilyGraphPosetWithBot P) where
  bot := mk ⊥ (Or.inl rfl); bot_le x := by rw [le_iff, val_mk]; exact bot_le
@[simp, grind =] theorem val_bot (P : Set ℕ) : (⊥ : PrimeFamilyGraphPosetWithBot P).val = ⊥ := (rfl)
/-- `PrimeFamilyGraphPosetWithBot P` is inhabited by `⊥`. -/
noncomputable instance instInhabited (P : Set ℕ) : Inhabited (PrimeFamilyGraphPosetWithBot P) := ⟨⊥⟩
/-- Locally finite order structure on `PrimeFamilyGraphPosetWithBot P`. -/
noncomputable instance instLocallyFiniteOrder (P : Set ℕ) :
    LocallyFiniteOrder (PrimeFamilyGraphPosetWithBot P) :=
  @Subtype.instLocallyFiniteOrder _ _ _ (Classical.decPred _) _
/-- Locally finite order-bot structure on `PrimeFamilyGraphPosetWithBot P`. -/
noncomputable instance instLocallyFiniteOrderBot (P : Set ℕ) :
    LocallyFiniteOrderBot (PrimeFamilyGraphPosetWithBot P) :=
  LocallyFiniteOrder.toLocallyFiniteOrderBot
/-- Induced-subposet order embedding `PrimeFamilyGraphPosetWithBot P ↪o ConnThresholdIso`. -/
noncomputable def toConnThresholdIsoOrderEmbedding (P : Set ℕ) :
    PrimeFamilyGraphPosetWithBot P ↪o ConnThresholdIso :=
  OrderEmbedding.ofMapLEIff val fun _ _ ↦ Iff.rfl
@[simp, grind =] theorem toConnThresholdIsoOrderEmbedding_apply
    (x : PrimeFamilyGraphPosetWithBot P) : toConnThresholdIsoOrderEmbedding P x = x.val := (rfl)
/-- Order embedding `PrimeFamilyGraphPoset P ↪o PrimeFamilyGraphPosetWithBot P`. -/
noncomputable def toWithBotOrderEmbedding (P : Set ℕ) :
    PrimeFamilyGraphPoset P ↪o PrimeFamilyGraphPosetWithBot P :=
  OrderEmbedding.ofMapLEIff (fun x ↦ mk x.val (Or.inr x.2)) fun _ _ ↦ Iff.rfl
@[simp, grind =] theorem val_toWithBotOrderEmbedding_apply (x : PrimeFamilyGraphPoset P) :
    (toWithBotOrderEmbedding P x).val = x.val := (rfl)
/-- Realization of `ZMod (p ^ k)` inside `PrimeFamilyGraphPosetWithBot P`. -/
noncomputable def ofPrimePow {p k : ℕ} (hpP : p ∈ P) (hp : p.Prime) (hk : 1 ≤ k) :
    PrimeFamilyGraphPosetWithBot P :=
  toWithBotOrderEmbedding P (PrimeFamilyGraphPoset.ofPrimePow hpP hp hk)
@[simp] theorem val_ofPrimePow {p k : ℕ} [NeZero p] (hpP : p ∈ P) (hp : p.Prime) (hk : 1 ≤ k) :
    (ofPrimePow hpP hp hk).val = toConnThresholdIso (groupAnnihilatorGraph (ZMod (p ^ k)))
      (connected_groupAnnihilatorGraph _) (isThresholdGraph_groupAnnihilatorGraph hp) := (rfl)
/-- Containment coincides with containment of threshold eigenvalue diagrams. -/
theorem le_iff_thresholdEigen (x y : PrimeFamilyGraphPosetWithBot P) :
    x ≤ y ↔ ConnThresholdIso.orderIsoThresholdEigenDiagram x.val ≤
      ConnThresholdIso.orderIsoThresholdEigenDiagram y.val :=
  (ConnThresholdIso.orderIsoThresholdEigenDiagram.map_rel_iff).symm
/-- Transposed degree-diagram characterization of `≤` for prime powers. -/
theorem ofPrimePow_le_iff_transpose_le {p₁ p₂ k₁ k₂ : ℕ} [NeZero p₁] [NeZero p₂]
    (hp₁P : p₁ ∈ P) (hp₁ : p₁.Prime) (hk₁ : 1 ≤ k₁) (hp₂P : p₂ ∈ P) (hp₂ : p₂.Prime)
    (hk₂ : 1 ≤ k₂) :
    ofPrimePow hp₁P hp₁ hk₁ ≤ ofPrimePow hp₂P hp₂ hk₂ ↔
      (degreeDiagram (groupAnnihilatorGraph (ZMod (p₁ ^ k₁)))).transpose ≤
        (degreeDiagram (groupAnnihilatorGraph (ZMod (p₂ ^ k₂)))).transpose :=
  PrimeFamilyGraphPoset.ofPrimePow_le_iff_transpose_le hp₁P hp₁ hk₁ hp₂P hp₂ hk₂
/-- Order comparison in `PrimeFamilyGraphPosetWithBot P` implies vertex-cardinality comparison. -/
theorem card_verts_le_of_le {p₁ p₂ k₁ k₂ : ℕ} (hp₁P : p₁ ∈ P) (hp₁ : p₁.Prime) (hk₁ : 1 ≤ k₁)
    (hp₂P : p₂ ∈ P) (hp₂ : p₂.Prime) (hk₂ : 1 ≤ k₂)
    (hle : ofPrimePow hp₁P hp₁ hk₁ ≤ ofPrimePow hp₂P hp₂ hk₂) : p₁ ^ k₁ ≤ p₂ ^ k₂ :=
  PrimeFamilyGraphPoset.card_verts_le_of_le hp₁P hp₁ hk₁ hp₂P hp₂ hk₂ hle
end PrimeFamilyGraphPosetWithBot

namespace PrimeFamilyEigenPosetWithBot
/-- Construct an element of `PrimeFamilyEigenPosetWithBot P`. -/
def mk (π : ThresholdEigenDiagram)
    (h : π = ⊥ ∨ ∃ (p k : ℕ), p ∈ P ∧ ∃ hp : p.Prime, 1 ≤ k ∧ have : NeZero p := ⟨hp.ne_zero⟩
      π.val = (degreeDiagram (groupAnnihilatorGraph (ZMod (p ^ k)))).transpose) :
    PrimeFamilyEigenPosetWithBot P := ⟨π, h⟩
/-- Underlying `ThresholdEigenDiagram`. -/
def val (π : PrimeFamilyEigenPosetWithBot P) : ThresholdEigenDiagram := π.1
/-- Coercion to `ThresholdEigenDiagram`. -/
instance instCoeOut (P : Set ℕ) :
    CoeOut (PrimeFamilyEigenPosetWithBot P) ThresholdEigenDiagram := ⟨val⟩
@[simp] theorem val_mk (π : ThresholdEigenDiagram) (h) : (mk (P := P) π h).val = π := (rfl)
@[ext] theorem ext {x y : PrimeFamilyEigenPosetWithBot P} (h : x.val = y.val) : x = y :=
  Subtype.ext h
/-- Partial order induced by `ThresholdEigenDiagram`. -/
instance instPartialOrder (P : Set ℕ) : PartialOrder (PrimeFamilyEigenPosetWithBot P) :=
  Subtype.partialOrder _
@[simp, grind =] theorem le_iff {x y : PrimeFamilyEigenPosetWithBot P} : x ≤ y ↔ x.val ≤ y.val :=
  Iff.rfl
@[simp, grind =] theorem lt_iff {x y : PrimeFamilyEigenPosetWithBot P} : x < y ↔ x.val < y.val :=
  Iff.rfl
/-- Decidable equality on `PrimeFamilyEigenPosetWithBot P`. -/
instance instDecidableEq (P : Set ℕ) : DecidableEq (PrimeFamilyEigenPosetWithBot P) :=
  fun x y ↦ decidable_of_iff (x.val = y.val) PrimeFamilyEigenPosetWithBot.ext_iff.symm
/-- Decidable ordering on `PrimeFamilyEigenPosetWithBot P`. -/
instance instDecidableLE (P : Set ℕ) : DecidableLE (PrimeFamilyEigenPosetWithBot P) :=
  fun x y ↦ decidable_of_iff (x.val ≤ y.val) le_iff.symm
/-- Decidable strict ordering on `PrimeFamilyEigenPosetWithBot P`. -/
instance instDecidableLT (P : Set ℕ) : DecidableLT (PrimeFamilyEigenPosetWithBot P) :=
  fun x y ↦ decidable_of_iff (x.val < y.val) lt_iff.symm
/-- Bottom element `⊥` of `PrimeFamilyEigenPosetWithBot P`. -/
instance instOrderBot (P : Set ℕ) : OrderBot (PrimeFamilyEigenPosetWithBot P) where
  bot := mk ⊥ (Or.inl rfl); bot_le π := by rw [le_iff, val_mk]; exact bot_le
@[simp, grind =] theorem val_bot (P : Set ℕ) : (⊥ : PrimeFamilyEigenPosetWithBot P).val = ⊥ := (rfl)
/-- `PrimeFamilyEigenPosetWithBot P` is inhabited by `⊥`. -/
instance instInhabited (P : Set ℕ) : Inhabited (PrimeFamilyEigenPosetWithBot P) := ⟨⊥⟩
/-- Locally finite order structure on `PrimeFamilyEigenPosetWithBot P`. -/
noncomputable instance instLocallyFiniteOrder (P : Set ℕ) :
    LocallyFiniteOrder (PrimeFamilyEigenPosetWithBot P) :=
  @Subtype.instLocallyFiniteOrder _ _ _ (Classical.decPred _) _
/-- Locally finite order-bot structure on `PrimeFamilyEigenPosetWithBot P`. -/
noncomputable instance instLocallyFiniteOrderBot (P : Set ℕ) :
    LocallyFiniteOrderBot (PrimeFamilyEigenPosetWithBot P) :=
  LocallyFiniteOrder.toLocallyFiniteOrderBot
/-- Induced-subposet order embedding `PrimeFamilyEigenPosetWithBot P ↪o ThresholdEigenDiagram`. -/
def toThresholdEigenDiagramOrderEmbedding (P : Set ℕ) :
    PrimeFamilyEigenPosetWithBot P ↪o ThresholdEigenDiagram :=
  OrderEmbedding.ofMapLEIff val fun _ _ ↦ Iff.rfl
@[simp, grind =] theorem toThresholdEigenDiagramOrderEmbedding_apply
    (π : PrimeFamilyEigenPosetWithBot P) :
    toThresholdEigenDiagramOrderEmbedding P π = π.val := (rfl)
/-- Order embedding `PrimeFamilyEigenPoset P ↪o PrimeFamilyEigenPosetWithBot P`. -/
def toWithBotOrderEmbedding (P : Set ℕ) :
    PrimeFamilyEigenPoset P ↪o PrimeFamilyEigenPosetWithBot P :=
  OrderEmbedding.ofMapLEIff (fun π ↦ mk π.val (Or.inr π.2)) fun _ _ ↦ Iff.rfl
@[simp, grind =] theorem val_toWithBotOrderEmbedding_apply (π : PrimeFamilyEigenPoset P) :
    (toWithBotOrderEmbedding P π).val = π.val := (rfl)
/-- Realization of `(degreeDiagram (Γ(ZMod (p ^ k)))).transpose` inside
`PrimeFamilyEigenPosetWithBot P`. -/
noncomputable def ofPrimePow {p k : ℕ} (hpP : p ∈ P) (hp : p.Prime) (hk : 1 ≤ k) :
    PrimeFamilyEigenPosetWithBot P := have : NeZero p := ⟨hp.ne_zero⟩
  mk (eigenOfPrimePow p k hp) (Or.inr ⟨p, k, hpP, hp, hk, ThresholdEigenDiagram.val_mk _ _⟩)
@[simp] theorem val_ofPrimePow {p k : ℕ} [NeZero p] (hpP : p ∈ P) (hp : p.Prime) (hk : 1 ≤ k) :
    (ofPrimePow hpP hp hk).val = ThresholdEigenDiagram.mk
      (degreeDiagram (groupAnnihilatorGraph (ZMod (p ^ k)))).transpose
      (isThresholdEigenPartition_transpose_degreeDiagram
        (isThresholdGraph_groupAnnihilatorGraph hp)) := (rfl)
end PrimeFamilyEigenPosetWithBot

private theorem graph_mem_eigen {P : Set ℕ} {x : ConnThresholdIso}
    (hx : ∃ p k, p ∈ P ∧ ∃ hp : p.Prime, 1 ≤ k ∧ have : NeZero p := ⟨hp.ne_zero⟩
      x = toConnThresholdIso (groupAnnihilatorGraph (ZMod (p ^ k)))
        (connected_groupAnnihilatorGraph _) (isThresholdGraph_groupAnnihilatorGraph hp)) :
    ∃ p k, p ∈ P ∧ ∃ hp : p.Prime, 1 ≤ k ∧ have : NeZero p := ⟨hp.ne_zero⟩
      (ConnThresholdIso.orderIsoThresholdEigenDiagram x).val =
        (degreeDiagram (groupAnnihilatorGraph (ZMod (p ^ k)))).transpose := by
  obtain ⟨p, k, hpP, hp, hk, rfl⟩ := hx; have : NeZero p := ⟨hp.ne_zero⟩
  exact ⟨p, k, hpP, hp, hk,
    ConnThresholdIso.val_orderIsoThresholdEigenDiagram_toConnThresholdIso _ _ _⟩

private theorem eigen_mem_graph {P : Set ℕ} {π : ThresholdEigenDiagram}
    (hπ : ∃ p k, p ∈ P ∧ ∃ hp : p.Prime, 1 ≤ k ∧ have : NeZero p := ⟨hp.ne_zero⟩
      π.val = (degreeDiagram (groupAnnihilatorGraph (ZMod (p ^ k)))).transpose) :
    ∃ p k, p ∈ P ∧ ∃ hp : p.Prime, 1 ≤ k ∧ have : NeZero p := ⟨hp.ne_zero⟩
      ConnThresholdIso.orderIsoThresholdEigenDiagram.symm π =
        toConnThresholdIso (groupAnnihilatorGraph (ZMod (p ^ k)))
          (connected_groupAnnihilatorGraph _) (isThresholdGraph_groupAnnihilatorGraph hp) := by
  obtain ⟨p, k, hpP, hp, hk, hπ⟩ := hπ; have : NeZero p := ⟨hp.ne_zero⟩
  refine ⟨p, k, hpP, hp, hk, ConnThresholdIso.orderIsoThresholdEigenDiagram.injective ?_⟩
  rw [OrderIso.apply_symm_apply]
  exact ThresholdEigenDiagram.ext
    (hπ.trans (ConnThresholdIso.val_orderIsoThresholdEigenDiagram_toConnThresholdIso _ _ _).symm)

/-- Corollary: order isomorphism `PrimeFamilyGraphPoset P ≃o
PrimeFamilyEigenPoset P`. -/
noncomputable def PrimeFamilyGraphPoset.orderIsoEigen (P : Set ℕ) :
    PrimeFamilyGraphPoset P ≃o PrimeFamilyEigenPoset P where
  toFun x := ⟨ConnThresholdIso.orderIsoThresholdEigenDiagram x.val, graph_mem_eigen x.2⟩
  invFun π := ⟨ConnThresholdIso.orderIsoThresholdEigenDiagram.symm π.val, eigen_mem_graph π.2⟩
  left_inv x := Subtype.ext (OrderIso.symm_apply_apply _ x.val)
  right_inv π := Subtype.ext (OrderIso.apply_symm_apply _ π.val)
  map_rel_iff' := ConnThresholdIso.orderIsoThresholdEigenDiagram.map_rel_iff

/-- Corollary: order isomorphism `PrimeFamilyGraphPoset P ≃o
PrimeFamilyShiftedPoset P`. -/
noncomputable def PrimeFamilyGraphPoset.orderIsoShifted (P : Set ℕ) :
    PrimeFamilyGraphPoset P ≃o PrimeFamilyShiftedPoset P where
  toFun x := ⟨ConnThresholdIso.orderIsoShiftedYoungDiagram x.val, by
    obtain ⟨p, k, hpP, hp, hk, hx⟩ := x.2; have : NeZero p := ⟨hp.ne_zero⟩
    exact ⟨p, k, hpP, hp, hk, by
      change ConnThresholdIso.orderIsoShiftedYoungDiagram x.1 = _
      rw [hx, ConnThresholdIso.orderIsoShiftedYoungDiagram_toConnThresholdIso]⟩⟩
  invFun S := ⟨ConnThresholdIso.orderIsoShiftedYoungDiagram.symm S.val, by
    obtain ⟨p, k, hpP, hp, hk, hS⟩ := S.2; have : NeZero p := ⟨hp.ne_zero⟩
    exact ⟨p, k, hpP, hp, hk, ConnThresholdIso.orderIsoShiftedYoungDiagram.injective (by
      rw [OrderIso.apply_symm_apply]
      exact hS.trans (ConnThresholdIso.orderIsoShiftedYoungDiagram_toConnThresholdIso _ _ _).symm)⟩⟩
  left_inv x := Subtype.ext (OrderIso.symm_apply_apply _ x.val)
  right_inv S := Subtype.ext (OrderIso.apply_symm_apply _ S.val)
  map_rel_iff' := ConnThresholdIso.orderIsoShiftedYoungDiagram.map_rel_iff

/-- Order isomorphism `PrimeFamilyEigenPoset P ≃o PrimeFamilyShiftedPoset P`. -/
noncomputable def PrimeFamilyEigenPoset.orderIsoShifted (P : Set ℕ) :
    PrimeFamilyEigenPoset P ≃o PrimeFamilyShiftedPoset P :=
  (PrimeFamilyGraphPoset.orderIsoEigen P).symm.trans (PrimeFamilyGraphPoset.orderIsoShifted P)

/-- Order isomorphism `PrimeFamilyGraphPosetWithBot P ≃o PrimeFamilyEigenPosetWithBot P`. -/
noncomputable def PrimeFamilyGraphPosetWithBot.orderIsoEigen (P : Set ℕ) :
    PrimeFamilyGraphPosetWithBot P ≃o PrimeFamilyEigenPosetWithBot P where
  toFun x := ⟨ConnThresholdIso.orderIsoThresholdEigenDiagram x.val, x.2.elim
    (fun hb ↦ Or.inl (by
      change ConnThresholdIso.orderIsoThresholdEigenDiagram x.1 = ⊥
      rw [hb, ConnThresholdIso.orderIsoThresholdEigenDiagram_bot]))
    (fun hx ↦ Or.inr (graph_mem_eigen hx))⟩
  invFun π := ⟨ConnThresholdIso.orderIsoThresholdEigenDiagram.symm π.val, π.2.elim
    (fun hb ↦ Or.inl (ConnThresholdIso.orderIsoThresholdEigenDiagram.injective (by
      rw [OrderIso.apply_symm_apply, ConnThresholdIso.orderIsoThresholdEigenDiagram_bot]
      exact hb)))
    (fun hπ ↦ Or.inr (eigen_mem_graph hπ))⟩
  left_inv x := Subtype.ext (OrderIso.symm_apply_apply _ x.val)
  right_inv π := Subtype.ext (OrderIso.apply_symm_apply _ π.val)
  map_rel_iff' := ConnThresholdIso.orderIsoThresholdEigenDiagram.map_rel_iff

end PrimeFamilyPosets

end Papers.arxiv_2205_08795
