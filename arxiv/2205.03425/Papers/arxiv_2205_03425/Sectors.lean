module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhao Zhang, Giuseppe Mussardo, "Hidden
   Bethe states in a partially integrable model", arXiv:2205.03425 (v3),
   https://arxiv.org/abs/2205.03425v3, DOI: https://doi.org/10.1103/PhysRevB.106.134420. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_03425.Model

/-!
# Krylov Particle-Content Sectors and Sector-Restricted Hamiltonian

Formalization of the particle-content Krylov sector decomposition of $(\mathbb{C}^N)^{\otimes L}$,
the sector-restricted Hamiltonian `\eqref{eq:hamsec}`, and the indistinguishable-particle
stabilizer subgroup $\mathfrak{S}_{n_1} \times \dots \times \mathfrak{S}_{n_N} \le \mathfrak{S}_L$
under standard Lean axioms.

## Main declarations

- **Particle counts and stabilizer symmetry**: `colorCount`, `colorCount_def`,
  `colorCount_comp_perm`, `ParticleContent`, `particleContentOfConfig`, `speciesStabilizer`,
  `speciesStabilizerEquiv`, `card_speciesStabilizer`.
- **Krylov sector decomposition and restricted Hamiltonian**: `sectorSubmodule`,
  `mem_sectorSubmodule_iff`, `sectorSubmodule_orthogonal`, `iSup_sectorSubmodule_eq_top`,
  `swapOp_mapsTo_sectorSubmodule`, `anisotropyOp_mapsTo_sectorSubmodule`,
  `hamiltonian_mapsTo_sectorSubmodule`, `translationOp_mapsTo_sectorSubmodule`, `pairCountOp`,
  `pairSwapOp`, `hamiltonian_sector_eq`.

## Source correspondence

- Source: `AFMXXZPRB2nd.tex` (`arXiv:2205.03425v3`).
- Section II (`\label{sec:hamsym}`, lines 113–122):
  - Krylov sector fragmentation and restricted Hamiltonian `\eqref{eq:hamsec}`: `colorCount`,
    `ParticleContent`, `sectorSubmodule`, `sectorSubmodule_orthogonal`,
    `iSup_sectorSubmodule_eq_top`, `hamiltonian_mapsTo_sectorSubmodule`,
    `hamiltonian_sector_eq`.
  - Indistinguishable-particle permutation stabilizer $\mathfrak{S}_{n_1} \times \dots \times
    \mathfrak{S}_{n_s} \le \mathfrak{S}_L$: `speciesStabilizer`, `speciesStabilizerEquiv`,
    `card_speciesStabilizer`.

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2205_03425

private lemma comp_swap_eq_self_of_eq {α β : Type*} [DecidableEq α] {f : α → β} {i j : α}
    (h : f i = f j) : f ∘ Equiv.swap i j = f := by
  ext k
  rcases eq_or_ne k i with rfl | hi
  · simpa using h.symm
  · rcases eq_or_ne k j with rfl | hj
    · simpa using h
    · simp [Equiv.swap_apply_of_ne_of_ne hi hj]

/-- Number of sites occupied by species (color) $a \in \mathrm{Fin}\, N$ in configuration $c$. -/
def colorCount {L N : ℕ} (a : Fin N) (c : Fin L → Fin N) : ℕ :=
  (Finset.univ.filter fun i : Fin L ↦ c i = a).card

/-- Defining filter-cardinality formula for `colorCount`. -/
theorem colorCount_def {L N : ℕ} (a : Fin N) (c : Fin L → Fin N) :
    colorCount a c = (Finset.univ.filter fun i : Fin L ↦ c i = a).card := by
  rfl

/-- Color counts are invariant under precomposition by any site permutation $\sigma \in
\mathfrak{S}_L$. -/
theorem colorCount_comp_perm {L N : ℕ} (a : Fin N) (c : Fin L → Fin N)
    (σ : Equiv.Perm (Fin L)) :
    colorCount a (c ∘ σ) = colorCount a c := by
  simp only [colorCount]
  refine Finset.card_bij (fun k _ ↦ σ k)
    (fun k hk ↦ by simpa using hk)
    (fun k₁ _ k₂ _ h ↦ σ.injective h)
    (fun k hk ↦ ⟨σ.symm k, by simpa using hk, by simp⟩)

/-- Conserved particle-content tuple $m : \mathrm{Fin}\, N \to \mathbb{N}$ satisfying
$\sum_{a=0}^{N-1} m(a) = L$. -/
abbrev ParticleContent (L N : ℕ) :=
  { m : Fin N → ℕ // ∑ a, m a = L }

theorem ParticleContent.ext {L N : ℕ} {m₁ m₂ : ParticleContent L N}
    (h : ∀ a, m₁.1 a = m₂.1 a) : m₁ = m₂ :=
  Subtype.ext (funext h)

/-- Particle content of a spin configuration $c : \mathrm{Fin}\, L \to \mathrm{Fin}\, N$. -/
def particleContentOfConfig {L N : ℕ} (c : Fin L → Fin N) : ParticleContent L N :=
  ⟨fun a ↦ colorCount a c, by
    have h := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset (Fin L)))
      (t := (Finset.univ : Finset (Fin N)))
      (f := c) (fun _ _ ↦ Finset.mem_univ _)
    simpa [colorCount] using h.symm⟩

@[simp]
theorem particleContentOfConfig_val_apply {L N : ℕ} (c : Fin L → Fin N) (a : Fin N) :
    (particleContentOfConfig c).1 a = colorCount a c := by
  rfl

/-- Subgroup $\mathrm{Stab}_{\mathfrak{S}_L}(c) \le \mathfrak{S}_L$ of site permutations
preserving the species at every site of $c$, representing indistinguishable-particle permutations
within each species. -/
def speciesStabilizer {L N : ℕ} (c : Fin L → Fin N) : Subgroup (Equiv.Perm (Fin L)) where
  carrier := { σ : Equiv.Perm (Fin L) | ∀ i, c (σ i) = c i }
  one_mem' _ := rfl
  mul_mem' {σ τ} hσ hτ i := (hσ (τ i)).trans (hτ i)
  inv_mem' {σ} hσ i := by
    have h := hσ (σ.symm i)
    simpa using h.symm

@[simp]
theorem mem_speciesStabilizer_iff {L N : ℕ} {c : Fin L → Fin N} {σ : Equiv.Perm (Fin L)} :
    σ ∈ speciesStabilizer c ↔ ∀ i, c (σ i) = c i := by
  rfl

/-- Membership in `speciesStabilizer c` is decidable. -/
scoped instance instDecidableMemSpeciesStabilizer
    {L N : ℕ} (c : Fin L → Fin N) :
    DecidablePred (· ∈ speciesStabilizer c) :=
  fun σ ↦ decidable_of_iff (∀ i, c (σ i) = c i) mem_speciesStabilizer_iff.symm

/-- Canonical group isomorphism $\mathrm{Stab}_{\mathfrak{S}_L}(c) \simeq*
\prod_{a=1}^N \mathfrak{S}_{\{i \mid c_i = a\}}$ decomposing the species-preserving site
permutations as the direct product of symmetric groups on each species fiber. -/
def speciesStabilizerEquiv {L N : ℕ} (c : Fin L → Fin N) :
    speciesStabilizer c ≃* ∀ a : Fin N, Equiv.Perm { i : Fin L // c i = a } where
  toFun σ a :=
    { toFun := fun i ↦ ⟨σ.1 i.1, (σ.2 i.1).trans i.2⟩
      invFun := fun i ↦ ⟨σ.1.symm i.1, ((speciesStabilizer c).inv_mem σ.2 i.1).trans i.2⟩
      left_inv := fun i ↦ by ext; simp
      right_inv := fun i ↦ by ext; simp }
  invFun f :=
    ⟨{ toFun := fun i ↦ (f (c i) ⟨i, rfl⟩).1
       invFun := fun i ↦ ((f (c i)).symm ⟨i, rfl⟩).1
       left_inv := fun i ↦ by
         dsimp only
         have key : ∀ (k : Fin L) (a : Fin N) (h1 : c k = c k) (h2 : c k = a),
             ((f (c k)).symm ⟨k, h1⟩).1 = ((f a).symm ⟨k, h2⟩).1 := by
           rintro k _ _ rfl; rfl
         rw [key ((f (c i) ⟨i, rfl⟩).1) (c i) rfl ((f (c i) ⟨i, rfl⟩).2)]
         exact congrArg Subtype.val ((f (c i)).symm_apply_apply ⟨i, rfl⟩)
       right_inv := fun i ↦ by
         dsimp only
         have key : ∀ (k : Fin L) (a : Fin N) (h1 : c k = c k) (h2 : c k = a),
             (f (c k) ⟨k, h1⟩).1 = (f a ⟨k, h2⟩).1 := by
           rintro k _ _ rfl; rfl
         rw [key (((f (c i)).symm ⟨i, rfl⟩).1) (c i) rfl (((f (c i)).symm ⟨i, rfl⟩).2)]
         exact congrArg Subtype.val ((f (c i)).apply_symm_apply ⟨i, rfl⟩) },
     fun i ↦ (f (c i) ⟨i, rfl⟩).2⟩
  left_inv σ := by ext i; rfl
  right_inv f := by
    ext a ⟨i, hi⟩
    subst hi
    rfl
  map_mul' σ τ := by ext a i; rfl

/-- The order of `speciesStabilizer c` equals $\prod_{a=0}^{N-1} (\mathrm{colorCount}\, a\, c)!$. -/
theorem card_speciesStabilizer {L N : ℕ} (c : Fin L → Fin N) :
    Fintype.card (speciesStabilizer c) = ∏ a : Fin N, (colorCount a c).factorial := by
  rw [Fintype.card_congr (speciesStabilizerEquiv c).toEquiv, Fintype.card_pi]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  rw [Fintype.card_perm, colorCount, Fintype.card_subtype]

/-- Krylov sector submodule $\mathcal{H}(m) \subseteq \mathcal{H}$ spanned by basis
configurations having particle content $m$. -/
def sectorSubmodule (L N : ℕ) (m : ParticleContent L N) :
    Submodule ℂ (SpinChainSpace L N) :=
  Submodule.span ℂ
    { v : SpinChainSpace L N |
      ∃ c : Fin L → Fin N, (∀ a, colorCount a c = m.1 a) ∧ v = basisKet c }

/-- Membership in `sectorSubmodule L N m` is characterized by vanishing on all configurations
whose color counts differ from $m$. -/
theorem mem_sectorSubmodule_iff {L N : ℕ} (m : ParticleContent L N)
    (ψ : SpinChainSpace L N) :
    ψ ∈ sectorSubmodule L N m ↔
      ∀ c : Fin L → Fin N, ψ c ≠ 0 → ∀ a, colorCount a c = m.1 a := by
  constructor
  · intro hψ
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hψ
    · rintro _ ⟨c₀, hc₀, rfl⟩ c hne a
      have hcc₀ : c = c₀ := by
        by_contra hneq
        exact hne (by simp [basisKet_apply, hneq])
      simpa [hcc₀] using hc₀ a
    · intro c hzero
      exact False.elim (hzero rfl)
    · intro φ₁ φ₂ _ _ ih₁ ih₂ c hsum a
      by_cases h1 : φ₁ c = 0
      · have h2 : φ₂ c ≠ 0 := fun h2 ↦ hsum (by simp [h1, h2])
        exact ih₂ c h2 a
      · exact ih₁ c h1 a
    · intro r φ _ ih c hsmul a
      have hφ : φ c ≠ 0 := fun h0 ↦ hsmul (by simp [h0])
      exact ih c hφ a
  · intro hψ
    rw [basisKet_repr ψ]
    refine Submodule.sum_mem _ fun c _ ↦ ?_
    by_cases hc : ψ c = 0
    · simp [hc]
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, hψ c hc, rfl⟩)

/-- Distinct particle-content sectors are mutually orthogonal. -/
theorem sectorSubmodule_orthogonal {L N : ℕ} {m₁ m₂ : ParticleContent L N}
    (h : m₁ ≠ m₂) :
    sectorSubmodule L N m₁ ⟂ sectorSubmodule L N m₂ := by
  simp only [sectorSubmodule, Submodule.isOrtho_span]
  rintro _ ⟨c₁, hc₁, rfl⟩ _ ⟨c₂, hc₂, rfl⟩
  have hne : c₁ ≠ c₂ := by
    rintro rfl
    apply h
    ext a
    rw [← hc₁ a, ← hc₂ a]
  rw [inner_basisKet]
  simp [hne]

/-- The Hilbert space decomposes as the supremum of all particle-content Krylov sectors. -/
theorem iSup_sectorSubmodule_eq_top (L N : ℕ) :
    ⨆ m : ParticleContent L N, sectorSubmodule L N m = ⊤ := by
  rw [eq_top_iff]
  intro ψ _
  rw [basisKet_repr ψ]
  refine Submodule.sum_mem _ fun c _ ↦ ?_
  refine Submodule.smul_mem _ _ ?_
  exact Submodule.mem_iSup_of_mem (particleContentOfConfig c)
    (Submodule.subset_span ⟨c, fun _ ↦ rfl, rfl⟩)

/-- Site-transposition operators map every particle-content sector into itself. -/
theorem swapOp_mapsTo_sectorSubmodule (L N : ℕ) (i j : Fin L)
    (m : ParticleContent L N) :
    Set.MapsTo (swapOp L N i j) (sectorSubmodule L N m) (sectorSubmodule L N m) := by
  intro ψ hψ
  simp only [SetLike.mem_coe, mem_sectorSubmodule_iff] at hψ ⊢
  intro c hne a
  rw [swapOp_apply] at hne
  rw [← colorCount_comp_perm a c (Equiv.swap i j)]
  exact hψ (c ∘ Equiv.swap i j) hne a

/-- Diagonal anisotropy projectors map every particle-content sector into itself. -/
theorem anisotropyOp_mapsTo_sectorSubmodule (L N : ℕ) [NeZero L] (i : Fin L)
    (m : ParticleContent L N) :
    Set.MapsTo (anisotropyOp L N i) (sectorSubmodule L N m) (sectorSubmodule L N m) := by
  intro ψ hψ
  simp only [SetLike.mem_coe, mem_sectorSubmodule_iff] at hψ ⊢
  intro c hne a
  have hψc : ψ c ≠ 0 := fun h0 ↦ hne (by simp [h0])
  exact hψ c hψc a

/-- The Hamiltonian preserves every particle-content Krylov sector $\mathcal{H}(m)$. -/
theorem hamiltonian_mapsTo_sectorSubmodule (L N : ℕ) [NeZero L] (Δ : ℝ)
    (m : ParticleContent L N) :
    Set.MapsTo (hamiltonian L N Δ) (sectorSubmodule L N m) (sectorSubmodule L N m) := by
  intro ψ hψ
  change hamiltonian L N Δ ψ ∈ sectorSubmodule L N m
  rw [hamiltonian_apply]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ ?_)
  · rw [transpositionOp_def]
    exact swapOp_mapsTo_sectorSubmodule L N i (i + 1) m hψ
  · exact anisotropyOp_mapsTo_sectorSubmodule L N i m hψ

/-- Lattice translation preserves every particle-content Krylov sector $\mathcal{H}(m)$. -/
theorem translationOp_mapsTo_sectorSubmodule (L N : ℕ) [NeZero L]
    (m : ParticleContent L N) :
    Set.MapsTo (translationOp L N) (sectorSubmodule L N m) (sectorSubmodule L N m) := by
  intro ψ hψ
  simp only [SetLike.mem_coe, mem_sectorSubmodule_iff] at hψ ⊢
  intro c hne a
  rw [translationOp_apply] at hne
  rw [← colorCount_comp_perm a c (Equiv.addRight (1 : Fin L))]
  exact hψ (c ∘ Equiv.addRight (1 : Fin L)) hne a

/-- Same-species nearest-neighbor pair projector $N_{i,i+1}^{(aa)}$ projecting onto
configurations with $c_i = c_{i+1} = a$. -/
def pairCountOp (L N : ℕ) [NeZero L] (i : Fin L) (a : Fin N) :
    SpinChainSpace L N →ₗ[ℂ] SpinChainSpace L N where
  toFun ψ := (WithLp.equiv 2 ((Fin L → Fin N) → ℂ)).symm
    fun c ↦ if c i = a ∧ c (i + 1) = a then ψ c else 0
  map_add' ψ φ := by
    ext c
    change (if c i = a ∧ c (i + 1) = a then (ψ + φ) c else 0) =
      (if c i = a ∧ c (i + 1) = a then ψ c else 0) +
        (if c i = a ∧ c (i + 1) = a then φ c else 0)
    split_ifs <;> simp
  map_smul' r ψ := by
    ext c
    change (if c i = a ∧ c (i + 1) = a then (r • ψ) c else 0) =
      r • (if c i = a ∧ c (i + 1) = a then ψ c else 0)
    split_ifs <;> simp

@[simp]
theorem pairCountOp_apply {L N : ℕ} [NeZero L] (i : Fin L) (a : Fin N)
    (ψ : SpinChainSpace L N) (c : Fin L → Fin N) :
    pairCountOp L N i a ψ c = if c i = a ∧ c (i + 1) = a then ψ c else 0 := by
  rfl

/-- Distinct-species nearest-neighbor transposition operator $P_{i,i+1}^{(ab)}$ exchanging
adjacent particles of species $a$ and $b$. -/
def pairSwapOp (L N : ℕ) [NeZero L] (i : Fin L) (a b : Fin N) :
    SpinChainSpace L N →ₗ[ℂ] SpinChainSpace L N where
  toFun ψ := (WithLp.equiv 2 ((Fin L → Fin N) → ℂ)).symm
    fun c ↦ if (c i = a ∧ c (i + 1) = b) ∨ (c i = b ∧ c (i + 1) = a)
      then ψ (c ∘ Equiv.swap i (i + 1)) else 0
  map_add' ψ φ := by
    ext c
    change (if (c i = a ∧ c (i + 1) = b) ∨ (c i = b ∧ c (i + 1) = a)
        then (ψ + φ) (c ∘ Equiv.swap i (i + 1)) else 0) =
      (if (c i = a ∧ c (i + 1) = b) ∨ (c i = b ∧ c (i + 1) = a)
        then ψ (c ∘ Equiv.swap i (i + 1)) else 0) +
      (if (c i = a ∧ c (i + 1) = b) ∨ (c i = b ∧ c (i + 1) = a)
        then φ (c ∘ Equiv.swap i (i + 1)) else 0)
    split_ifs <;> simp
  map_smul' r ψ := by
    ext c
    change (if (c i = a ∧ c (i + 1) = b) ∨ (c i = b ∧ c (i + 1) = a)
        then (r • ψ) (c ∘ Equiv.swap i (i + 1)) else 0) =
      r • (if (c i = a ∧ c (i + 1) = b) ∨ (c i = b ∧ c (i + 1) = a)
        then ψ (c ∘ Equiv.swap i (i + 1)) else 0)
    split_ifs <;> simp

@[simp]
theorem pairSwapOp_apply {L N : ℕ} [NeZero L] (i : Fin L) (a b : Fin N)
    (ψ : SpinChainSpace L N) (c : Fin L → Fin N) :
    pairSwapOp L N i a b ψ c =
      if (c i = a ∧ c (i + 1) = b) ∨ (c i = b ∧ c (i + 1) = a)
        then ψ (c ∘ Equiv.swap i (i + 1)) else 0 := by
  rfl

/-- Each operator `pairCountOp L N i a` maps every sector submodule into itself. -/
theorem pairCountOp_mapsTo_sectorSubmodule (L N : ℕ) [NeZero L] (i : Fin L)
    (a : Fin N) (m : ParticleContent L N) :
    Set.MapsTo (pairCountOp L N i a) (sectorSubmodule L N m) (sectorSubmodule L N m) := by
  intro ψ hψ
  simp only [SetLike.mem_coe, mem_sectorSubmodule_iff] at hψ ⊢
  intro c hne a'
  have hψc : ψ c ≠ 0 := fun h0 ↦ hne (by simp [h0])
  exact hψ c hψc a'

/-- Each operator `pairSwapOp L N i a b` maps every sector submodule into itself. -/
theorem pairSwapOp_mapsTo_sectorSubmodule (L N : ℕ) [NeZero L] (i : Fin L)
    (a b : Fin N) (m : ParticleContent L N) :
    Set.MapsTo (pairSwapOp L N i a b) (sectorSubmodule L N m) (sectorSubmodule L N m) := by
  intro ψ hψ
  simp only [SetLike.mem_coe, mem_sectorSubmodule_iff] at hψ ⊢
  intro c hne a'
  have hψc : ψ (c ∘ Equiv.swap i (i + 1)) ≠ 0 := fun h0 ↦ hne (by simp [h0])
  rw [← colorCount_comp_perm a' c (Equiv.swap i (i + 1))]
  exact hψ (c ∘ Equiv.swap i (i + 1)) hψc a'

private lemma colorCount_pos_of_apply {L N : ℕ} (c : Fin L → Fin N) (i : Fin L) :
    0 < colorCount (c i) c := by
  rw [colorCount]
  exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩

private lemma sector_bond_eq {L N : ℕ} [NeZero L] (Δ : ℝ) (m : ParticleContent L N)
    (ψ : sectorSubmodule L N m) (i : Fin L) (c : Fin L → Fin N) :
    (transpositionOp L N i (ψ : SpinChainSpace L N) +
        (2 * (Δ : ℂ)) • anisotropyOp L N i (ψ : SpinChainSpace L N)) c =
      ((1 + 2 * (Δ : ℂ)) *
        ∑ a ∈ Finset.univ.filter (fun a : Fin N ↦ 0 < m.1 a),
          pairCountOp L N i a (ψ : SpinChainSpace L N) c) +
        ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦
            p.1 < p.2 ∧ 0 < m.1 p.1 ∧ 0 < m.1 p.2),
          pairSwapOp L N i p.1 p.2 (ψ : SpinChainSpace L N) c := by
  by_cases hc : ∀ a, colorCount a c = m.1 a
  · have hpos1 : 0 < m.1 (c i) := hc (c i) ▸ colorCount_pos_of_apply c i
    have hpos2 : 0 < m.1 (c (i + 1)) := hc (c (i + 1)) ▸ colorCount_pos_of_apply c (i + 1)
    rcases lt_trichotomy (c i) (c (i + 1)) with hlt | heq | hgt
    · have h1 : (transpositionOp L N i (ψ : SpinChainSpace L N) +
          (2 * (Δ : ℂ)) • anisotropyOp L N i (ψ : SpinChainSpace L N)) c =
          (ψ : SpinChainSpace L N) (c ∘ Equiv.swap i (i + 1)) := by
        simp [hlt.ne]
      have h2 : (∑ a ∈ Finset.univ.filter (fun a : Fin N ↦ 0 < m.1 a),
          pairCountOp L N i a (ψ : SpinChainSpace L N) c) = 0 := by
        refine Finset.sum_eq_zero fun a _ ↦ ?_
        simp only [pairCountOp_apply, ite_eq_right_iff, and_imp]
        rintro rfl hne
        exact False.elim (hlt.ne hne.symm)
      have h3 : (∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦
            p.1 < p.2 ∧ 0 < m.1 p.1 ∧ 0 < m.1 p.2),
          pairSwapOp L N i p.1 p.2 (ψ : SpinChainSpace L N) c) =
          (ψ : SpinChainSpace L N) (c ∘ Equiv.swap i (i + 1)) := by
        rw [Finset.sum_eq_single (c i, c (i + 1))]
        · simp
        · rintro ⟨a, b⟩ hab hne
          simp only [pairSwapOp_apply, ite_eq_right_iff]
          rintro (⟨rfl, rfl⟩ | ⟨hba1, hba2⟩)
          · exact False.elim (hne rfl)
          · rw [Finset.mem_filter] at hab
            exact False.elim (hlt.not_gt (hba1 ▸ hba2 ▸ hab.2.1))
        · intro hnot
          exact False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hpos1, hpos2⟩))
      rw [h1, h2, h3]
      ring
    · have hswap : c ∘ Equiv.swap i (i + 1) = c := comp_swap_eq_self_of_eq heq
      have h1 : (transpositionOp L N i (ψ : SpinChainSpace L N) +
          (2 * (Δ : ℂ)) • anisotropyOp L N i (ψ : SpinChainSpace L N)) c =
          (1 + 2 * (Δ : ℂ)) * (ψ : SpinChainSpace L N) c := by
        simp only [PiLp.add_apply, PiLp.smul_apply, transpositionOp_apply, anisotropyOp_apply,
          heq, ↓reduceIte, smul_eq_mul, hswap]
        ring
      have h2 : (∑ a ∈ Finset.univ.filter (fun a : Fin N ↦ 0 < m.1 a),
          pairCountOp L N i a (ψ : SpinChainSpace L N) c) = (ψ : SpinChainSpace L N) c := by
        rw [Finset.sum_eq_single (c i)]
        · simp [heq]
        · intro a _ hne
          simp only [pairCountOp_apply, ite_eq_right_iff, and_imp]
          intro hci _
          exact False.elim (hne hci.symm)
        · intro hnot
          exact False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos1⟩))
      have h3 : (∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦
            p.1 < p.2 ∧ 0 < m.1 p.1 ∧ 0 < m.1 p.2),
          pairSwapOp L N i p.1 p.2 (ψ : SpinChainSpace L N) c) = 0 := by
        refine Finset.sum_eq_zero fun ⟨a, b⟩ hab ↦ ?_
        rw [Finset.mem_filter] at hab
        simp only [pairSwapOp_apply, ite_eq_right_iff]
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact False.elim (hab.2.1.ne heq)
        · exact False.elim (hab.2.1.ne heq.symm)
      rw [h1, h2, h3]
      ring
    · have h1 : (transpositionOp L N i (ψ : SpinChainSpace L N) +
          (2 * (Δ : ℂ)) • anisotropyOp L N i (ψ : SpinChainSpace L N)) c =
          (ψ : SpinChainSpace L N) (c ∘ Equiv.swap i (i + 1)) := by
        simp [hgt.ne']
      have h2 : (∑ a ∈ Finset.univ.filter (fun a : Fin N ↦ 0 < m.1 a),
          pairCountOp L N i a (ψ : SpinChainSpace L N) c) = 0 := by
        refine Finset.sum_eq_zero fun a _ ↦ ?_
        simp only [pairCountOp_apply, ite_eq_right_iff, and_imp]
        rintro rfl hne
        exact False.elim (hgt.ne hne)
      have h3 : (∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦
            p.1 < p.2 ∧ 0 < m.1 p.1 ∧ 0 < m.1 p.2),
          pairSwapOp L N i p.1 p.2 (ψ : SpinChainSpace L N) c) =
          (ψ : SpinChainSpace L N) (c ∘ Equiv.swap i (i + 1)) := by
        rw [Finset.sum_eq_single (c (i + 1), c i)]
        · simp
        · rintro ⟨a, b⟩ hab hne
          simp only [pairSwapOp_apply, ite_eq_right_iff]
          rintro (⟨hba1, hba2⟩ | ⟨rfl, rfl⟩)
          · rw [Finset.mem_filter] at hab
            exact False.elim (hgt.not_gt (hba1 ▸ hba2 ▸ hab.2.1))
          · exact False.elim (hne rfl)
        · intro hnot
          exact False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, hpos2, hpos1⟩))
      rw [h1, h2, h3]
      ring
  · have hψ0 : (ψ : SpinChainSpace L N) c = 0 := by
      by_contra hne
      exact hc ((mem_sectorSubmodule_iff m ψ).mp ψ.2 c hne)
    have hψswap0 : (ψ : SpinChainSpace L N) (c ∘ Equiv.swap i (i + 1)) = 0 := by
      by_contra hne
      apply hc
      intro a
      rw [← colorCount_comp_perm a c (Equiv.swap i (i + 1))]
      exact (mem_sectorSubmodule_iff m ψ).mp ψ.2 (c ∘ Equiv.swap i (i + 1)) hne a
    simp [hψ0, hψswap0]

/-- Sector-restricted Hamiltonian decomposition: on each particle-content sector $m$,
$H$ acts as $\sum_{i=1}^L [(1 + 2\Delta)\sum_A N_{i,i+1}^{(AA)} + \sum_{A < B} P_{i,i+1}^{(AB)}]$
restricted to active species $A, B$ with $m(A), m(B) > 0$. -/
theorem hamiltonian_sector_eq (L N : ℕ) [NeZero L] (Δ : ℝ)
    (m : ParticleContent L N) :
    (hamiltonian L N Δ).restrict (hamiltonian_mapsTo_sectorSubmodule L N Δ m) =
      ∑ i : Fin L,
        ((1 + 2 * (Δ : ℂ)) •
          ∑ a ∈ Finset.univ.filter (fun a : Fin N ↦ 0 < m.1 a),
            (pairCountOp L N i a).restrict (pairCountOp_mapsTo_sectorSubmodule L N i a m) +
          ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦
              p.1 < p.2 ∧ 0 < m.1 p.1 ∧ 0 < m.1 p.2),
            (pairSwapOp L N i p.1 p.2).restrict
              (pairSwapOp_mapsTo_sectorSubmodule L N i p.1 p.2 m)) := by
  ext ψ c
  simp only [LinearMap.sum_apply, LinearMap.add_apply, LinearMap.smul_apply,
    Submodule.coe_sum, Submodule.coe_add, Submodule.coe_smul_of_tower]
  change ((hamiltonian L N Δ) (ψ : SpinChainSpace L N)) c =
    (∑ i : Fin L,
      ((1 + 2 * (Δ : ℂ)) •
        ∑ a ∈ Finset.univ.filter (fun a : Fin N ↦ 0 < m.1 a),
          (pairCountOp L N i a (ψ : SpinChainSpace L N) : SpinChainSpace L N) +
        ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦
            p.1 < p.2 ∧ 0 < m.1 p.1 ∧ 0 < m.1 p.2),
          (pairSwapOp L N i p.1 p.2 (ψ : SpinChainSpace L N) : SpinChainSpace L N))) c
  rw [hamiltonian_apply, spinChain_sum_apply, spinChain_sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [PiLp.add_apply, PiLp.smul_apply, spinChain_sum_apply, smul_eq_mul]
  exact sector_bond_eq Δ m ψ i c

end Papers.arxiv_2205_03425

end
