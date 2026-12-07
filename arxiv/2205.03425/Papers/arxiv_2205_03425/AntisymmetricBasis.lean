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
public import Papers.arxiv_2205_03425.Sectors
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Order
public import Mathlib.GroupTheory.Perm.Fin

/-!
# Maximally Antisymmetrized Scar Basis and Figure 1 Configurations

Formalization of Section III.A and Figure 1 of Zhang
and Mussardo (`arXiv:2205.03425v3`), constructing the ordered $n$-site configurations
`SiteConfig L n`, the maximally antisymmetrized basis kets `scarBasisKet`, orthogonality, the
$\binom{L}{n}$-dimensional subspace `scarSubspace`, embedding into the corresponding Krylov sector
`scarParticleContent`, the Figure 1 examples, and general state expansions `scarState` under
standard Lean axioms.

## Main declarations

- **Ordered site configurations**: `SiteConfig`, `le_of_siteConfig`, `siteConfig_eq_iff_image_eq`,
  `siteConfigEquivPowersetCard`, `card_siteConfig`, `bondSwapConfig`,
  `mem_range_bondSwapConfig_iff`, `bondSwapConfig_bondSwapConfig`.
- **Maximally antisymmetrized basis and Figure 1**: `complSites`, `card_complSites`,
  `complSiteIso`, `coe_complSiteIso_apply`, `scarConfig`, `scarSign`, `scarBasisKet`,
  `fig1Config12`, `fig1Config35`, `inner_scarBasisKet`, `normSq_scarBasisKet`,
  `linearIndependent_scarBasisKet`, `scarSubspace`, `finrank_scarSubspace`, `scarParticleContent`,
  `scarBasisKet_mem_sectorSubmodule`, `scarSubspace_le_sectorSubmodule`.
- **State expansion and norm**: `scarState`, `scarState_def`, `scarState_mem_scarSubspace`,
  `normSq_scarState`, `sum_scarConfig_comp_perm`.

## Source correspondence

- Source: `AFMXXZPRB2nd.tex` (`arXiv:2205.03425v3`),
  Section III.A (`\eqref{eq:basis}`, `\eqref{eq:eigstate}`, lines 131–164) and Figure 1
  (`basis.jpg`).

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2205_03425

/-! ### 1. Ordered site configurations -/

/-- Strictly increasing $n$-site configuration $0 \le i_0 < \dots < i_{n-1} < L$ of the repeated
species on a chain of length $L$, modeled as an order embedding $\mathrm{Fin}\, n \hookrightarrow_o
\mathrm{Fin}\, L$. -/
abbrev SiteConfig (L n : ℕ) := Fin n ↪o Fin L

/-- Existence of an $n$-site configuration on a chain of length $L$ implies $n \le L$. -/
theorem le_of_siteConfig {L n : ℕ} (I : SiteConfig L n) : n ≤ L := by
  simpa using Fintype.card_le_of_injective I I.injective

/-- Two ordered site configurations are equal if and only if they have the same image finset. -/
theorem siteConfig_eq_iff_image_eq {L n : ℕ} (I J : SiteConfig L n) :
    I = J ↔ Finset.univ.image I = Finset.univ.image J := by
  refine ⟨fun h ↦ h ▸ rfl, fun h ↦ ?_⟩
  have hcard : (Finset.univ.image J).card = n := by
    rw [Finset.card_image_of_injective _ J.injective, Finset.card_fin]
  have hI : I = (Finset.univ.image J).orderEmbOfFin hcard :=
    Finset.orderEmbOfFin_unique' hcard fun x ↦ h ▸ Finset.mem_image_of_mem I (Finset.mem_univ x)
  have hJ : J = (Finset.univ.image J).orderEmbOfFin hcard :=
    Finset.orderEmbOfFin_unique' hcard fun x ↦ Finset.mem_image_of_mem J (Finset.mem_univ x)
  exact hI.trans hJ.symm

/-- Canonical bijection between ordered $n$-site configurations `SiteConfig L n` and $n$-element
subsets of `Fin L`. -/
def siteConfigEquivPowersetCard (L n : ℕ) :
    SiteConfig L n ≃ Finset.powersetCard n (Finset.univ : Finset (Fin L)) where
  toFun I :=
    ⟨Finset.univ.image I, Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, by
        rw [Finset.card_image_of_injective _ I.injective, Finset.card_fin]⟩⟩
  invFun s := s.1.orderEmbOfFin (Finset.mem_powersetCard.mp s.2).2
  left_inv I :=
    (Finset.orderEmbOfFin_unique' _ fun x ↦
      Finset.mem_image_of_mem I (Finset.mem_univ x)).symm
  right_inv s := by
    ext j
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun ⟨a, ha⟩ ↦ ha ▸ Finset.orderEmbOfFin_mem s.1 (Finset.mem_powersetCard.mp s.2).2 a,
      fun hj ↦ ?_⟩
    let e := s.1.orderIsoOfFin (Finset.mem_powersetCard.mp s.2).2
    exact ⟨e.symm ⟨j, hj⟩, by
      rw [← Finset.coe_orderIsoOfFin_apply]
      exact congrArg Subtype.val (e.apply_symm_apply ⟨j, hj⟩)⟩

/-- The number of $n$-site configurations on a chain of length $L$ is $\binom{L}{n}$. -/
theorem card_siteConfig (L n : ℕ) :
    Fintype.card (SiteConfig L n) = L.choose n := by
  rw [Fintype.card_congr (siteConfigEquivPowersetCard L n), Fintype.card_coe,
    Finset.card_powersetCard, Finset.card_fin]

/-! ### 2. Maximally antisymmetrized basis and Figure 1 -/

/-- Complement finset of background sites not occupied by the repeated species in `I`. -/
def complSites {L n : ℕ} (I : SiteConfig L n) : Finset (Fin L) :=
  Finset.univ \ Finset.univ.image I

/-- Defining formula for `complSites`. -/
theorem complSites_def {L n : ℕ} (I : SiteConfig L n) :
    complSites I = Finset.univ \ Finset.univ.image I := by
  rfl

@[simp]
theorem mem_complSites_iff {L n : ℕ} {I : SiteConfig L n} {j : Fin L} :
    j ∈ complSites I ↔ j ∉ Set.range I := by
  simp [complSites]

/-- Every $n$-site configuration leaves exactly $L - n$ complement sites. -/
theorem card_complSites {L n : ℕ} (I : SiteConfig L n) :
    (complSites I).card = L - n := by
  rw [complSites, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Fintype.card_fin, Finset.card_image_of_injective _ I.injective, Finset.card_fin]

/-- Order isomorphism enumerating the $L - n$ complement sites in strictly increasing order. -/
def complSiteIso {L n : ℕ} (I : SiteConfig L n) : Fin (L - n) ≃o complSites I :=
  (complSites I).orderIsoOfFin (card_complSites I)

/-- Underlying site value of `complSiteIso I k`. -/
theorem coe_complSiteIso_apply {L n : ℕ} (I : SiteConfig L n) (k : Fin (L - n)) :
    (complSiteIso I k : Fin L) = (complSites I).orderEmbOfFin (card_complSites I) k := by
  rw [complSiteIso, Finset.coe_orderIsoOfFin_apply]

/-- Computational spin configuration placing the repeated species `colors 0` on `Set.range I` and
the $\sigma$-permuted distinct background species `colors 1, ..., colors (L - n)` on
`complSites I`. -/
def scarConfig {L N n : ℕ} (colors : Fin ((L - n) + 1) ↪ Fin N) (I : SiteConfig L n)
    (σ : Equiv.Perm (Fin (L - n))) : Fin L → Fin N :=
  fun j ↦
    if hj : j ∈ complSites I then
      colors (Fin.succ (σ ((complSiteIso I).symm ⟨j, hj⟩)))
    else
      colors 0

@[simp]
theorem scarConfig_apply_site {L N n : ℕ} (colors : Fin ((L - n) + 1) ↪ Fin N)
    (I : SiteConfig L n) (σ : Equiv.Perm (Fin (L - n))) (a : Fin n) :
    scarConfig colors I σ (I a) = colors 0 := by
  have hnot : I a ∉ complSites I := by simp
  simp [scarConfig, hnot]

@[simp]
theorem scarConfig_apply_compl {L N n : ℕ} (colors : Fin ((L - n) + 1) ↪ Fin N)
    (I : SiteConfig L n) (σ : Equiv.Perm (Fin (L - n))) (k : Fin (L - n)) :
    scarConfig colors I σ (complSiteIso I k) = colors (Fin.succ (σ k)) := by
  have hmem : (complSiteIso I k : Fin L) ∈ complSites I := (complSiteIso I k).2
  simp only [scarConfig, dite_eq_left_of_eq_true (eq_true hmem)]
  have hsub : (⟨(complSiteIso I k : Fin L), hmem⟩ : complSites I) = complSiteIso I k := rfl
  rw [hsub, OrderIso.symm_apply_apply]

/-- Evaluation of `scarConfig` on a complement site $j \in \mathrm{complSites}\, I$. -/
theorem scarConfig_apply_mem_complSites {L N n : ℕ} (colors : Fin ((L - n) + 1) ↪ Fin N)
    (I : SiteConfig L n) (σ : Equiv.Perm (Fin (L - n))) {j : Fin L} (hj : j ∈ complSites I) :
    scarConfig colors I σ j = colors (Fin.succ (σ ((complSiteIso I).symm ⟨j, hj⟩))) := by
  simp [scarConfig, hj]

/-- Evaluation of `scarConfig` on a repeated-species site $j \notin \mathrm{complSites}\, I$. -/
theorem scarConfig_apply_notMem_complSites {L N n : ℕ} (colors : Fin ((L - n) + 1) ↪ Fin N)
    (I : SiteConfig L n) (σ : Equiv.Perm (Fin (L - n))) {j : Fin L} (hj : j ∉ complSites I) :
    scarConfig colors I σ j = colors 0 := by
  simp [scarConfig, hj]

/-- Defining site-evaluation formula for `scarConfig`. -/
theorem scarConfig_def {L N n : ℕ} (colors : Fin ((L - n) + 1) ↪ Fin N) (I : SiteConfig L n)
    (σ : Equiv.Perm (Fin (L - n))) :
    scarConfig colors I σ =
      fun j ↦
        if hj : j ∈ complSites I then
          colors (Fin.succ (σ ((complSiteIso I).symm ⟨j, hj⟩)))
        else
          colors 0 := by
  rfl

/-- A site carries the repeated species `colors 0` in `scarConfig colors I σ` if and only if it
belongs to `Set.range I`. -/
theorem scarConfig_eq_zero_iff {L N n : ℕ} (colors : Fin ((L - n) + 1) ↪ Fin N)
    (I : SiteConfig L n) (σ : Equiv.Perm (Fin (L - n))) (j : Fin L) :
    scarConfig colors I σ j = colors 0 ↔ j ∈ Set.range I := by
  rw [scarConfig]
  split_ifs with hj
  · have hmem : j ∉ Set.range I := mem_complSites_iff.mp hj
    simp only [colors.apply_eq_iff_eq, hmem, iff_false]
    exact Fin.succ_ne_zero _
  · have hmem : j ∈ Set.range I := by simpa using hj
    simp [hmem]

/-- Two `scarConfig` configurations coincide if and only if both their site configurations and
their background permutations coincide. -/
theorem scarConfig_eq_iff {L N n : ℕ} (colors : Fin ((L - n) + 1) ↪ Fin N)
    (I J : SiteConfig L n) (σ τ : Equiv.Perm (Fin (L - n))) :
    scarConfig colors I σ = scarConfig colors J τ ↔ I = J ∧ σ = τ := by
  refine ⟨fun h ↦ ?_, fun ⟨hI, hσ⟩ ↦ hI ▸ hσ ▸ rfl⟩
  have hIJ : I = J := by
    rw [siteConfig_eq_iff_image_eq]
    ext j
    simp only [Finset.mem_image, Finset.mem_univ, true_and, ← Set.mem_range]
    rw [← scarConfig_eq_zero_iff colors I σ j, ← scarConfig_eq_zero_iff colors J τ j, h]
  subst hIJ
  refine ⟨rfl, Equiv.ext fun k ↦ ?_⟩
  have hk := congrFun h (complSiteIso I k)
  rwa [scarConfig_apply_compl, scarConfig_apply_compl, colors.apply_eq_iff_eq, Fin.succ_inj] at hk

/-- Parity sign $(-1)^{\sum_{a=1}^n i_a}$ (in 1-indexed site coordinates $i_a = (I(a) : \mathbb{N})
+ 1$) of `\eqref{eq:basis}`. -/
def scarSign {L n : ℕ} (I : SiteConfig L n) : ℂ :=
  (-1 : ℂ) ^ (∑ a : Fin n, ((I a : ℕ) + 1))

/-- Defining formula for `scarSign`. -/
theorem scarSign_def {L n : ℕ} (I : SiteConfig L n) :
    scarSign I = (-1 : ℂ) ^ (∑ a : Fin n, ((I a : ℕ) + 1)) := by
  rfl

/-- Squaring `scarSign I` gives `1`. -/
theorem scarSign_mul_self {L n : ℕ} (I : SiteConfig L n) :
    scarSign I * scarSign I = 1 := by
  rw [scarSign, ← pow_add, ← two_mul, pow_mul]; norm_num

private lemma star_scarSign {L n : ℕ} (I : SiteConfig L n) :
    (starRingEnd ℂ) (scarSign I) = scarSign I := by
  simp [scarSign]

/-- Squaring the complex-cast permutation sign gives `1`. -/
theorem cast_sign_mul_self {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) :
    ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign σ : ℤ) : ℂ) = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

/-- Converting `((-1 : ℤˣ) ^ k : ℂ)` to `(-1 : ℂ) ^ k`. -/
theorem cast_units_neg_one_pow (k : ℕ) :
    ((((-1 : ℤˣ) ^ k : ℤˣ) : ℤ) : ℂ) = (-1 : ℂ) ^ k := by
  induction k with
  | zero => simp
  | succ r ih => rw [pow_succ, Units.val_mul, Int.cast_mul, ih, pow_succ]; simp

/-- Maximally antisymmetrized basis ket $|i_1, \dots, i_n\rangle$ of `\eqref{eq:basis}`:
$\sum_{\sigma \in \mathfrak{S}_{L-n}} \mathrm{sgn}(\sigma)\, (-1)^{\sum_{a=1}^n i_a}\,
|i_1, \dots, i_n; \sigma(c_2 \cdots c_{L-n})\rangle$. -/
noncomputable def scarBasisKet {L N n : ℕ} (colors : Fin ((L - n) + 1) ↪ Fin N)
    (I : SiteConfig L n) : SpinChainSpace L N :=
  ∑ σ : Equiv.Perm (Fin (L - n)),
    (((Equiv.Perm.sign σ : ℤ) : ℂ) * scarSign I) • basisKet (scarConfig colors I σ)

/-- Defining expansion of `scarBasisKet`. -/
theorem scarBasisKet_def {L N n : ℕ} (colors : Fin ((L - n) + 1) ↪ Fin N)
    (I : SiteConfig L n) :
    scarBasisKet colors I =
      ∑ σ : Equiv.Perm (Fin (L - n)),
        (((Equiv.Perm.sign σ : ℤ) : ℂ) * scarSign I) • basisKet (scarConfig colors I σ) := by
  rfl

/-- First example configuration $|1, 2\rangle$ (`0` and `1` in `Fin 5`) from Figure 1
($L = 5, n = 2, N = 4$). -/
def fig1Config12 : SiteConfig 5 2 :=
  OrderEmbedding.ofStrictMono ![0, 1] (by intro a b hab; fin_cases a <;> fin_cases b <;> simp_all)

/-- Second example configuration $|3, 5\rangle$ (`2` and `4` in `Fin 5`) from Figure 1
($L = 5, n = 2, N = 4$). -/
def fig1Config35 : SiteConfig 5 2 :=
  OrderEmbedding.ofStrictMono ![2, 4] (by intro a b hab; fin_cases a <;> fin_cases b <;> simp_all)

/-- In Figure 1, the basis state $|1, 2\rangle$ carries prefactor $(-1)^{1 + 2} = -1$. -/
theorem scarSign_fig1Config12 : scarSign fig1Config12 = -1 := by
  have h0 : fig1Config12 0 = 0 := by rfl
  have h1 : fig1Config12 1 = 1 := by rfl
  rw [scarSign, Fin.sum_univ_two, h0, h1]; norm_num

/-- In Figure 1, the basis state $|3, 5\rangle$ carries prefactor $(-1)^{3 + 5} = 1$. -/
theorem scarSign_fig1Config35 : scarSign fig1Config35 = 1 := by
  have h0 : fig1Config35 0 = 2 := by rfl
  have h1 : fig1Config35 1 = 4 := by rfl
  rw [scarSign, Fin.sum_univ_two, h0, h1]; norm_num

/-- Reference computational configuration of $|1, 2\rangle$ in Figure 1 at $\sigma = 1$. -/
theorem scarConfig_fig1Config12 :
    scarConfig (Function.Embedding.refl (Fin 4)) fig1Config12 1 = ![0, 0, 1, 2, 3] := by
  have hf0 : fig1Config12 0 = 0 := by rfl
  have hf1 : fig1Config12 1 = 1 := by rfl
  have hiso : (fun k : Fin 3 ↦ (complSiteIso fig1Config12 k : Fin 5)) = ![2, 3, 4] := by
    have h1 : (fun k : Fin 3 ↦ (complSiteIso fig1Config12 k : Fin 5)) =
        (complSites fig1Config12).orderEmbOfFin (card_complSites fig1Config12) :=
      funext fun k ↦ coe_complSiteIso_apply fig1Config12 k
    rw [h1]
    refine (Finset.orderEmbOfFin_unique (card_complSites fig1Config12) ?_ ?_).symm
    · intro k; fin_cases k <;> simp [complSites, Fin.exists_fin_two, hf0, hf1]
    · intro a b hab; fin_cases a <;> fin_cases b <;> simp_all
  have hs0 := scarConfig_apply_site (Function.Embedding.refl (Fin 4)) fig1Config12 1 0
  have hs1 := scarConfig_apply_site (Function.Embedding.refl (Fin 4)) fig1Config12 1 1
  have hc0 := scarConfig_apply_compl (Function.Embedding.refl (Fin 4)) fig1Config12 1 0
  have hc1 := scarConfig_apply_compl (Function.Embedding.refl (Fin 4)) fig1Config12 1 1
  have hc2 := scarConfig_apply_compl (Function.Embedding.refl (Fin 4)) fig1Config12 1 2
  have hi0 : (complSiteIso fig1Config12 0 : Fin 5) = 2 := by simpa using congrFun hiso 0
  have hi1 : (complSiteIso fig1Config12 1 : Fin 5) = 3 := by simpa using congrFun hiso 1
  have hi2 : (complSiteIso fig1Config12 2 : Fin 5) = 4 := by simpa using congrFun hiso 2
  rw [hf0] at hs0; rw [hf1] at hs1
  rw [hi0] at hc0; rw [hi1] at hc1; rw [hi2] at hc2
  refine funext fun j ↦ ?_
  fin_cases j <;> simp [hs0, hs1, hc0, hc1, hc2]

/-- Reference computational configuration of $|3, 5\rangle$ in Figure 1 at $\sigma = 1$. -/
theorem scarConfig_fig1Config35 :
    scarConfig (Function.Embedding.refl (Fin 4)) fig1Config35 1 = ![1, 2, 0, 3, 0] := by
  have hf0 : fig1Config35 0 = 2 := by rfl
  have hf1 : fig1Config35 1 = 4 := by rfl
  have hiso : (fun k : Fin 3 ↦ (complSiteIso fig1Config35 k : Fin 5)) = ![0, 1, 3] := by
    have h1 : (fun k : Fin 3 ↦ (complSiteIso fig1Config35 k : Fin 5)) =
        (complSites fig1Config35).orderEmbOfFin (card_complSites fig1Config35) :=
      funext fun k ↦ coe_complSiteIso_apply fig1Config35 k
    rw [h1]
    refine (Finset.orderEmbOfFin_unique (card_complSites fig1Config35) ?_ ?_).symm
    · intro k; fin_cases k <;> simp [complSites, Fin.exists_fin_two, hf0, hf1]
    · intro a b hab; fin_cases a <;> fin_cases b <;> simp_all
  have hs0 := scarConfig_apply_site (Function.Embedding.refl (Fin 4)) fig1Config35 1 0
  have hs1 := scarConfig_apply_site (Function.Embedding.refl (Fin 4)) fig1Config35 1 1
  have hc0 := scarConfig_apply_compl (Function.Embedding.refl (Fin 4)) fig1Config35 1 0
  have hc1 := scarConfig_apply_compl (Function.Embedding.refl (Fin 4)) fig1Config35 1 1
  have hc2 := scarConfig_apply_compl (Function.Embedding.refl (Fin 4)) fig1Config35 1 2
  have hi0 : (complSiteIso fig1Config35 0 : Fin 5) = 0 := by simpa using congrFun hiso 0
  have hi1 : (complSiteIso fig1Config35 1 : Fin 5) = 1 := by simpa using congrFun hiso 1
  have hi2 : (complSiteIso fig1Config35 2 : Fin 5) = 3 := by simpa using congrFun hiso 2
  rw [hf0] at hs0; rw [hf1] at hs1
  rw [hi0] at hc0; rw [hi1] at hc1; rw [hi2] at hc2
  refine funext fun j ↦ ?_
  fin_cases j <;> simp [hs0, hs1, hc0, hc1, hc2]

/-- Orthogonal inner-product formula $\langle I | J \rangle = (L - n)!\, \delta_{I, J}$ for the
maximally antisymmetrized basis. -/
theorem inner_scarBasisKet {L N n : ℕ} (colors : Fin ((L - n) + 1) ↪ Fin N)
    (I J : SiteConfig L n) :
    inner ℂ (scarBasisKet colors I) (scarBasisKet colors J) =
      if (I : Fin n → Fin L) = J then ((L - n).factorial : ℂ) else 0 := by
  classical
  rw [scarBasisKet, scarBasisKet, sum_inner]
  simp_rw [inner_sum, inner_smul_left, inner_smul_right, inner_basisKet, scarConfig_eq_iff]
  split_ifs with hIJ
  · have hIJ' : I = J := DFunLike.coe_injective hIJ
    subst hIJ'
    have hterm : ∀ σ : Equiv.Perm (Fin (L - n)),
        ∑ τ : Equiv.Perm (Fin (L - n)),
          (starRingEnd ℂ) (((Equiv.Perm.sign σ : ℤ) : ℂ) * scarSign I) *
            ((((Equiv.Perm.sign τ : ℤ) : ℂ) * scarSign I) *
              if True ∧ σ = τ then (1 : ℂ) else 0) = 1 := by
      intro σ
      rw [Finset.sum_eq_single σ]
      · simp only [and_self, ↓reduceIte, mul_one, map_mul, map_intCast, star_scarSign]
        calc (((Equiv.Perm.sign σ : ℤ) : ℂ) * scarSign I) *
              (((Equiv.Perm.sign σ : ℤ) : ℂ) * scarSign I)
            = (((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign σ : ℤ) : ℂ)) *
                (scarSign I * scarSign I) := by ring
          _ = 1 := by rw [cast_sign_mul_self, scarSign_mul_self, mul_one]
      · intro τ _ hne; simp [hne.symm]
      · intro habs; exact False.elim (habs (Finset.mem_univ σ))
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
      mul_one]
  · have hIJ' : I ≠ J := fun h ↦ hIJ (congrArg DFunLike.coe h)
    exact Finset.sum_eq_zero fun σ _ ↦ Finset.sum_eq_zero fun τ _ ↦ by simp [hIJ']

/-- Self inner product $\langle I | I \rangle = (L - n)!$ of a scar basis ket. -/
theorem inner_scarBasisKet_self {L N n : ℕ} (colors : Fin ((L - n) + 1) ↪ Fin N)
    (I : SiteConfig L n) :
    inner ℂ (scarBasisKet colors I) (scarBasisKet colors I) = ((L - n).factorial : ℂ) := by
  rw [inner_scarBasisKet, ite_eq_left rfl]

/-- Orthogonality $\langle I | J \rangle = 0$ for distinct ordered configurations $I \ne J$. -/
theorem inner_scarBasisKet_of_ne {L N n : ℕ} (colors : Fin ((L - n) + 1) ↪ Fin N)
    {I J : SiteConfig L n} (hIJ : I ≠ J) :
    inner ℂ (scarBasisKet colors I) (scarBasisKet colors J) = 0 := by
  rw [inner_scarBasisKet, ite_eq_right (fun h ↦ absurd (DFunLike.coe_injective h) hIJ)]

/-- Squared norm $\| |i_1, \dots, i_n\rangle \|^2 = (L - n)!$ of each maximally antisymmetrized
basis ket. -/
theorem normSq_scarBasisKet {L N n : ℕ} (colors : Fin ((L - n) + 1) ↪ Fin N)
    (I : SiteConfig L n) :
    ‖scarBasisKet colors I‖ ^ 2 = ((L - n).factorial : ℝ) := by
  have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (scarBasisKet colors I)
  rw [inner_scarBasisKet_self] at h
  exact RCLike.ofReal_injective (K := ℂ) (by simpa using h.symm)

/-- Every maximally antisymmetrized basis ket is nonzero. -/
theorem scarBasisKet_ne_zero {L N n : ℕ} (colors : Fin ((L - n) + 1) ↪ Fin N)
    (I : SiteConfig L n) :
    scarBasisKet colors I ≠ 0 := by
  intro h0
  have hnorm := normSq_scarBasisKet colors I
  rw [h0, norm_zero, sq, mul_zero] at hnorm
  exact Nat.factorial_ne_zero (L - n) (Nat.cast_eq_zero.mp hnorm.symm)

/-- The maximally antisymmetrized basis kets `scarBasisKet colors` are linearly independent over
$\mathbb{C}$. -/
theorem linearIndependent_scarBasisKet {L N n : ℕ} (colors : Fin ((L - n) + 1) ↪ Fin N) :
    LinearIndependent ℂ (scarBasisKet colors) :=
  linearIndependent_of_ne_zero_of_inner_eq_zero (scarBasisKet_ne_zero colors)
    fun _ _ hIJ ↦ inner_scarBasisKet_of_ne colors hIJ

/-- Subspace $\mathcal{V}_{\mathrm{scar}} \le \mathcal{H}$ spanned by the maximally
antisymmetrized basis `scarBasisKet colors`. -/
noncomputable def scarSubspace {L N n : ℕ} (colors : Fin ((L - n) + 1) ↪ Fin N) :
    Submodule ℂ (SpinChainSpace L N) :=
  Submodule.span ℂ (Set.range (scarBasisKet colors))

/-- Defining span characterization of `scarSubspace`. -/
theorem scarSubspace_def {L N n : ℕ} (colors : Fin ((L - n) + 1) ↪ Fin N) :
    scarSubspace colors = Submodule.span ℂ (Set.range (scarBasisKet colors)) := by
  rfl

/-- The dimension of `scarSubspace colors` equals $\binom{L}{n}$. -/
theorem finrank_scarSubspace {L N n : ℕ} (colors : Fin ((L - n) + 1) ↪ Fin N) :
    Module.finrank ℂ (scarSubspace colors) = L.choose n := by
  rw [scarSubspace, finrank_span_eq_card (linearIndependent_scarBasisKet colors),
    card_siteConfig]

/-- In every `scarConfig colors I σ`, the repeated species `colors 0` appears exactly $n$ times. -/
@[simp]
theorem colorCount_scarConfig_zero {L N n : ℕ} (colors : Fin ((L - n) + 1) ↪ Fin N)
    (I : SiteConfig L n) (σ : Equiv.Perm (Fin (L - n))) :
    colorCount (colors 0) (scarConfig colors I σ) = n := by
  rw [colorCount_def]
  have hfilter : (Finset.univ.filter fun j : Fin L ↦ scarConfig colors I σ j = colors 0) =
      Finset.univ.image I := by ext j; simp [scarConfig_eq_zero_iff]
  rw [hfilter, Finset.card_image_of_injective _ I.injective, Finset.card_fin]

/-- In every `scarConfig colors I σ`, each background species `colors (Fin.succ k)` appears
exactly once. -/
@[simp]
theorem colorCount_scarConfig_succ {L N n : ℕ} (colors : Fin ((L - n) + 1) ↪ Fin N)
    (I : SiteConfig L n) (σ : Equiv.Perm (Fin (L - n))) (k : Fin (L - n)) :
    colorCount (colors (Fin.succ k)) (scarConfig colors I σ) = 1 := by
  rw [colorCount_def]
  have hfilter :
      (Finset.univ.filter fun j : Fin L ↦ scarConfig colors I σ j = colors (Fin.succ k)) =
        {(complSiteIso I (σ.symm k)).1} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun hj ↦ ?_, fun h ↦ h ▸ by simp⟩
    rw [scarConfig] at hj
    split_ifs at hj with hc
    · rw [colors.apply_eq_iff_eq, Fin.succ_inj] at hj
      have h1 : (complSiteIso I).symm ⟨j, hc⟩ = σ.symm k := Equiv.eq_symm_apply σ |>.mpr hj
      exact congrArg Subtype.val ((complSiteIso I).eq_symm_apply.mp h1.symm).symm
    · rw [colors.apply_eq_iff_eq] at hj
      exact False.elim (Fin.succ_ne_zero k hj.symm)
  rw [hfilter, Finset.card_singleton]

/-- Any color outside `Set.range colors` has count zero in `scarConfig colors I σ`. -/
theorem colorCount_scarConfig_of_notMem_range {L N n : ℕ} (colors : Fin ((L - n) + 1) ↪ Fin N)
    (I : SiteConfig L n) (σ : Equiv.Perm (Fin (L - n))) {a : Fin N}
    (ha : a ∉ Set.range colors) :
    colorCount a (scarConfig colors I σ) = 0 := by
  rw [colorCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro j _ hj
  apply ha
  rw [scarConfig] at hj
  split_ifs at hj with hc <;> exact ⟨_, hj⟩

/-- Particle content of `scarConfig colors I σ` is independent of `I` and `σ`. -/
theorem colorCount_scarConfig_eq {L N n : ℕ} (colors : Fin ((L - n) + 1) ↪ Fin N)
    (I J : SiteConfig L n) (σ τ : Equiv.Perm (Fin (L - n))) (a : Fin N) :
    colorCount a (scarConfig colors I σ) = colorCount a (scarConfig colors J τ) := by
  by_cases ha : a ∈ Set.range colors
  · rcases ha with ⟨idx, rfl⟩
    exact Fin.cases (by simp) (fun k ↦ by simp) idx
  · rw [colorCount_scarConfig_of_notMem_range colors I σ ha,
      colorCount_scarConfig_of_notMem_range colors J τ ha]

/-- Particle-content tuple $\{c_0^n, c_1, \dots, c_{L-n}\}$ of the maximally antisymmetrized
sector for $n \le L$. -/
def scarParticleContent {L N n : ℕ} (hn : n ≤ L) (colors : Fin ((L - n) + 1) ↪ Fin N) :
    ParticleContent L N :=
  particleContentOfConfig (scarConfig colors (Fin.castLEOrderEmb hn) 1)

@[simp]
theorem scarParticleContent_zero {L N n : ℕ} (hn : n ≤ L)
    (colors : Fin ((L - n) + 1) ↪ Fin N) :
    (scarParticleContent hn colors).1 (colors 0) = n := by
  rw [scarParticleContent, particleContentOfConfig_val_apply, colorCount_scarConfig_zero]

@[simp]
theorem scarParticleContent_succ {L N n : ℕ} (hn : n ≤ L)
    (colors : Fin ((L - n) + 1) ↪ Fin N) (k : Fin (L - n)) :
    (scarParticleContent hn colors).1 (colors (Fin.succ k)) = 1 := by
  rw [scarParticleContent, particleContentOfConfig_val_apply, colorCount_scarConfig_succ]

/-- Every maximally antisymmetrized basis ket lies in the Krylov sector
`sectorSubmodule L N (scarParticleContent hn colors)`. -/
theorem scarBasisKet_mem_sectorSubmodule {L N n : ℕ} (hn : n ≤ L)
    (colors : Fin ((L - n) + 1) ↪ Fin N) (I : SiteConfig L n) :
    scarBasisKet colors I ∈ sectorSubmodule L N (scarParticleContent hn colors) := by
  rw [scarBasisKet]
  refine Submodule.sum_mem _ fun σ _ ↦ Submodule.smul_mem _ _ ?_
  rw [mem_sectorSubmodule_iff]
  intro c hc a
  have hce : c = scarConfig colors I σ := by
    by_contra hne; exact hc (by simp [basisKet_apply, hne])
  rw [hce, scarParticleContent, particleContentOfConfig_val_apply]
  exact colorCount_scarConfig_eq colors I (Fin.castLEOrderEmb hn) σ 1 a

/-- The maximally antisymmetrized subspace is a submodule of the corresponding Krylov sector. -/
theorem scarSubspace_le_sectorSubmodule {L N n : ℕ} (hn : n ≤ L)
    (colors : Fin ((L - n) + 1) ↪ Fin N) :
    scarSubspace colors ≤ sectorSubmodule L N (scarParticleContent hn colors) := by
  rw [scarSubspace, Submodule.span_le]
  rintro _ ⟨I, rfl⟩
  exact scarBasisKet_mem_sectorSubmodule hn colors I

/-! ### 3. Bond-swapped site configurations, permutation transport, and state expansions -/

/-- Image of an $n$-site configuration under exchanging sites $j$ and $j + 1$. -/
def bondSwapConfig {L n : ℕ} [NeZero L] (j : Fin L) (I : SiteConfig L n) : SiteConfig L n :=
  ((Finset.univ.image I).image (Equiv.swap j (j + 1))).orderEmbOfFin (by
    rw [Finset.card_image_of_injective _ (Equiv.swap j (j + 1)).injective,
      Finset.card_image_of_injective _ I.injective, Finset.card_fin])

/-- Characterization of the occupied site range of `bondSwapConfig j I`. -/
theorem mem_range_bondSwapConfig_iff {L n : ℕ} [NeZero L] (j : Fin L) (I : SiteConfig L n)
    (x : Fin L) :
    x ∈ Set.range (bondSwapConfig j I) ↔ Equiv.swap j (j + 1) x ∈ Set.range I := by
  rw [bondSwapConfig, Finset.range_orderEmbOfFin, Finset.coe_image, Finset.coe_image,
    Finset.coe_univ, Set.image_univ, Set.mem_image]
  exact ⟨fun ⟨y, hy, hxy⟩ ↦ hxy ▸ by simpa using hy,
    fun hx ↦ ⟨Equiv.swap j (j + 1) x, hx, by simp⟩⟩

@[simp]
theorem bondSwapConfig_bondSwapConfig {L n : ℕ} [NeZero L] (j : Fin L) (I : SiteConfig L n) :
    bondSwapConfig j (bondSwapConfig j I) = I := by
  rw [siteConfig_eq_iff_image_eq]
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, ← Set.mem_range,
    mem_range_bondSwapConfig_iff, Equiv.swap_apply_self]

/-- Helper identity expressing the permutation action on background indices in `scarBasisKet`. -/
theorem sum_scarConfig_comp_perm {L N n : ℕ} (colors : Fin ((L - n) + 1) ↪ Fin N)
    (I J : SiteConfig L n) (π : Equiv.Perm (Fin L)) (τ : Equiv.Perm (Fin (L - n)))
    (hcompl : ∀ x : Fin L, π x ∈ complSites I ↔ x ∈ complSites J)
    (hiso : ∀ k : Fin (L - n), π (complSiteIso J k) = complSiteIso I (τ k)) :
    (∑ σ : Equiv.Perm (Fin (L - n)),
      (((Equiv.Perm.sign σ : ℤ) : ℂ) * scarSign I) • basisKet (scarConfig colors I σ ∘ π)) =
      (((Equiv.Perm.sign τ : ℤ) : ℂ) * scarSign I * scarSign J) • scarBasisKet colors J := by
  have hcfg : ∀ σ : Equiv.Perm (Fin (L - n)),
      scarConfig colors I σ ∘ π = scarConfig colors J (σ * τ) := by
    intro σ
    ext x
    by_cases hx : x ∈ complSites J
    · let k := (complSiteIso J).symm ⟨x, hx⟩
      have hxk : (complSiteIso J k : Fin L) = x :=
        congrArg Subtype.val ((complSiteIso J).apply_symm_apply ⟨x, hx⟩)
      simp only [Function.comp_apply, ← hxk, hiso, scarConfig_apply_compl, Equiv.Perm.mul_apply]
    · have hπx : π x ∉ complSites I := mt (hcompl x).mp hx
      simp only [Function.comp_apply, scarConfig, dite_eq_right_of_eq_false (eq_false hx),
        dite_eq_right_of_eq_false (eq_false hπx)]
  simp_rw [hcfg, scarBasisKet, Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight τ) _ _ fun σ ↦ ?_
  simp only [Equiv.coe_mulRight, smul_smul]
  congr 1
  rw [Equiv.Perm.sign_mul, Units.val_mul, Int.cast_mul]
  calc ((Equiv.Perm.sign σ : ℤ) : ℂ) * scarSign I
      = ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          (((Equiv.Perm.sign τ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ)) *
          (scarSign I * (scarSign J * scarSign J)) := by
            rw [cast_sign_mul_self, scarSign_mul_self, mul_one, mul_one]
    _ = (((Equiv.Perm.sign τ : ℤ) : ℂ) * scarSign I * scarSign J) *
          ((((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ)) * scarSign J) := by
            ring

/-- Cyclic wrap-around identity `(L - 1) + 1 = 0` in `Fin L`. -/
theorem fin_last_add_one_eq_zero (L : ℕ) [NeZero L] :
    (⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩ : Fin L) + 1 = 0 := by
  have hpos : 0 < L := NeZero.pos L
  ext; simp [Fin.val_add, Nat.sub_add_cancel hpos]

/-- Expansion $|v\rangle = \sum_{I} w_I |I\rangle$ of a state in `scarSubspace colors` with
amplitude weights $w : \mathrm{SiteConfig}\, L\, n \to \mathbb{C}$ (`\eqref{eq:eigstate}`). -/
noncomputable def scarState {L N n : ℕ} (colors : Fin ((L - n) + 1) ↪ Fin N)
    (w : SiteConfig L n → ℂ) : SpinChainSpace L N :=
  ∑ I : SiteConfig L n, w I • scarBasisKet colors I

/-- Defining sum expansion of `scarState`. -/
theorem scarState_def {L N n : ℕ} (colors : Fin ((L - n) + 1) ↪ Fin N)
    (w : SiteConfig L n → ℂ) :
    scarState colors w = ∑ I : SiteConfig L n, w I • scarBasisKet colors I := by
  rfl

/-- Every `scarState colors w` belongs to `scarSubspace colors`. -/
theorem scarState_mem_scarSubspace {L N n : ℕ} (colors : Fin ((L - n) + 1) ↪ Fin N)
    (w : SiteConfig L n → ℂ) :
    scarState colors w ∈ scarSubspace colors :=
  Submodule.sum_mem _ fun I _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨I, rfl⟩)

/-- Squared norm $\| \sum_I w_I |I\rangle \|^2 = (L - n)! \sum_I \|w_I\|^2$. -/
theorem normSq_scarState {L N n : ℕ} (colors : Fin ((L - n) + 1) ↪ Fin N)
    (w : SiteConfig L n → ℂ) :
    ‖scarState colors w‖ ^ 2 = ((L - n).factorial : ℝ) * ∑ I : SiteConfig L n, ‖w I‖ ^ 2 := by
  classical
  rw [scarState_def, norm_sq_eq_re_inner (𝕜 := ℂ), sum_inner]
  simp_rw [inner_sum, inner_smul_left, inner_smul_right, inner_scarBasisKet]
  have hdiag : ∀ I : SiteConfig L n,
      (∑ J : SiteConfig L n,
        (starRingEnd ℂ) (w I) *
          (w J * if (I : Fin n → Fin L) = J then ((L - n).factorial : ℂ) else 0)) =
        ((((L - n).factorial : ℝ) * ‖w I‖ ^ 2 : ℝ) : ℂ) := fun I ↦ by
    rw [Finset.sum_eq_single I]
    · simp only [↓reduceIte]
      calc (starRingEnd ℂ) (w I) * (w I * ((L - n).factorial : ℂ))
          = ((L - n).factorial : ℂ) * ((starRingEnd ℂ) (w I) * w I) := by ring
        _ = ((L - n).factorial : ℂ) * ((‖w I‖ : ℝ) : ℂ) ^ 2 := by rw [RCLike.conj_mul]; rfl
        _ = ((((L - n).factorial : ℝ) * ‖w I‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    · intro J _ hne
      have hne' : (I : Fin n → Fin L) ≠ J := fun h ↦ hne.symm (DFunLike.coe_injective h)
      simp [hne']
    · intro habs; exact False.elim (habs (Finset.mem_univ I))
  simp_rw [hdiag, ← Complex.ofReal_sum, ← Finset.mul_sum]
  rfl

end Papers.arxiv_2205_03425

end
