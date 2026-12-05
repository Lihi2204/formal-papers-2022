module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhao Zhang, Giuseppe Mussardo, "Hidden
   Bethe states in a partially integrable model", arXiv:2205.03425 (v1),
   https://arxiv.org/abs/2205.03425v1, DOI: https://doi.org/10.1103/PhysRevB.106.134420. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_03425.Model
public import Papers.arxiv_2205_03425.Sectors
import Mathlib.Data.Finset.Sort
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.Ring

/-!
# Multi-Species Fermionic Basis and Nearest-Neighbor Bond Actions

Formalization of the multi-species background-antisymmetrized fermionic basis kets
`multiSpeciesKet`, wave-function sector antisymmetry `IsSectorAntisymmetric`, and nearest-neighbor
transposition and diagonal anisotropy bond actions in Section IV and Appendix C of Zhang and
Mussardo (`arXiv:2205.03425v1`) under standard Lean axioms.

## Main declarations

- **Lexicographic order and multi-species fermionic kets**: `siteColorLt`, `siteColorLt_def`,
  `siteColorLt_strictTotalOrder`, `multiSpeciesKet`, `multiSpeciesKet_of_not_injective`,
  `multiSpeciesKet_comp_perm`, `normSq_multiSpeciesKet`, `multiSpeciesKet_ne_zero`.
- **Sector antisymmetry and bond actions**: `IsSectorAntisymmetric`, `IsSectorAntisymmetric_def`,
  `sectorKetSum_comp_perm`, `swapColorsAt`, `swapColorsAt_def`, `swapPositionsAt`,
  `swapPositionsAt_def`, `swapColorsAt_eq_swapPositionsAt_comp_swap`,
  `transpositionOp_multiSpeciesKet_empty`, `anisotropyOp_multiSpeciesKet_empty`,
  `transpositionOp_multiSpeciesKet_hop`, `anisotropyOp_multiSpeciesKet_hop`,
  `transpositionOp_multiSpeciesKet_adj_swapColors`,
  `transpositionOp_multiSpeciesKet_adj_swapPositions`, `anisotropyOp_multiSpeciesKet_adj`.

## Source correspondence

- Source: `AFMXXZPRB2nd.tex` (`arXiv:2205.03425v1`).
- Section IV (`\label{sec:multi}`, `\eqref{eq:multieig}`–`\eqref{eq:multiwf}`, lines 376–395) and
  Appendix C (`\label{sec:Smat}`, lines 618–635).

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2205_03425

/-! ### 1. Multi-species fermionic kets, sector antisymmetry, and bond actions -/

/-- Lexicographic strict order on coordinate-color pairs $(q, c) \in \mathrm{Fin}\, L \times
\mathrm{Fin}\, m$, ordering first by lattice coordinate and breaking ties by species index. -/
def siteColorLt {L m : ℕ} (x y : Fin L × Fin m) : Prop :=
  x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2 < y.2)

/-- Unfolded characterization of `siteColorLt`. -/
theorem siteColorLt_def {L m : ℕ} (x y : Fin L × Fin m) :
    siteColorLt x y ↔ x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2 < y.2) := by rfl

/-- `siteColorLt` is irreflexive, transitive, and trichotomous on $\mathrm{Fin}\, L \times
\mathrm{Fin}\, m$. -/
theorem siteColorLt_strictTotalOrder {L m : ℕ} :
    (∀ x : Fin L × Fin m, ¬ siteColorLt x x) ∧
      (∀ {x y z : Fin L × Fin m}, siteColorLt x y → siteColorLt y z → siteColorLt x z) ∧
      (∀ x y : Fin L × Fin m, siteColorLt x y ∨ x = y ∨ siteColorLt y x) := by
  refine ⟨fun x ↦ ?_, fun {x y z} hxy hyz ↦ ?_, fun x y ↦ ?_⟩
  · rintro (h | ⟨_, h⟩) <;> exact lt_irrefl _ h
  · rcases hxy with hxy | ⟨hx1, hx2⟩ <;> rcases hyz with hyz | ⟨hy1, hy2⟩
    · exact Or.inl (lt_trans hxy hyz)
    · exact Or.inl (hy1 ▸ hxy)
    · exact Or.inl (hx1 ▸ hyz)
    · exact Or.inr ⟨hx1.trans hy1, lt_trans hx2 hy2⟩
  · rcases lt_trichotomy x.1 y.1 with h1 | h1 | h1
    · exact Or.inl (Or.inl h1)
    · rcases lt_trichotomy x.2 y.2 with h2 | h2 | h2
      · exact Or.inl (Or.inr ⟨h1, h2⟩)
      · exact Or.inr (Or.inl (Prod.ext h1 h2))
      · exact Or.inr (Or.inr (Or.inr ⟨h1.symm, h2⟩))
    · exact Or.inr (Or.inr (Or.inl h1))

private def occSites {L m n : ℕ} (x : Fin n → Fin L × Fin m) : Finset (Fin L) :=
  Finset.univ.image (Prod.fst ∘ x)

private lemma card_occSites {L m n : ℕ} {x : Fin n → Fin L × Fin m}
    (hx : Function.Injective (Prod.fst ∘ x)) : (occSites x).card = n := by
  rw [occSites, Finset.card_image_of_injective _ hx, Finset.card_fin]

private lemma card_compl_occSites {L m n : ℕ} {x : Fin n → Fin L × Fin m}
    (hx : Function.Injective (Prod.fst ∘ x)) : (occSites x)ᶜ.card = L - n := by
  rw [Finset.card_compl, Fintype.card_fin, card_occSites hx]

private noncomputable def occEquiv {L m n : ℕ} {x : Fin n → Fin L × Fin m}
    (hx : Function.Injective (Prod.fst ∘ x)) : Fin n ≃ ↑(occSites x) :=
  Equiv.ofBijective
    (fun a ↦ ⟨(x a).1, Finset.mem_image_of_mem (Prod.fst ∘ x) (Finset.mem_univ a)⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun a b h ↦ hx (congrArg Subtype.val h), by
        rw [Fintype.card_coe, card_occSites hx, Fintype.card_fin]⟩)

private noncomputable def occPerm {L m n : ℕ} {x : Fin n → Fin L × Fin m}
    (hx : Function.Injective (Prod.fst ∘ x)) : Equiv.Perm (Fin n) :=
  (occEquiv hx).trans ((occSites x).orderIsoOfFin (card_occSites hx)).toEquiv.symm

private lemma orderEmb_occPerm_apply {L m n : ℕ} {x : Fin n → Fin L × Fin m}
    (hx : Function.Injective (Prod.fst ∘ x)) (a : Fin n) :
    (occSites x).orderEmbOfFin (card_occSites hx) (occPerm hx a) = (x a).1 := by
  change (((occSites x).orderIsoOfFin (card_occSites hx))
    (((occSites x).orderIsoOfFin (card_occSites hx)).toEquiv.symm (occEquiv hx a))).1 = (x a).1
  simp [occEquiv]

private lemma occPerm_eq_of_forall {L m n : ℕ} {x : Fin n → Fin L × Fin m}
    (hx : Function.Injective (Prod.fst ∘ x)) (π : Equiv.Perm (Fin n))
    (hπ : ∀ a, (occSites x).orderEmbOfFin (card_occSites hx) (π a) = (x a).1) :
    occPerm hx = π :=
  Equiv.ext fun a ↦ ((occSites x).orderEmbOfFin (card_occSites hx)).injective
    ((orderEmb_occPerm_apply hx a).trans (hπ a).symm)

private noncomputable def complRank {L k : ℕ} (S : Finset (Fin L)) (hS : Sᶜ.card = k)
    {s : Fin L} (hs : s ∉ S) : Fin k :=
  (Sᶜ.orderIsoOfFin hS).symm ⟨s, Finset.mem_compl.mpr hs⟩

private lemma complRank_congr {L k : ℕ} {S₁ S₂ : Finset (Fin L)} (h : S₁ = S₂)
    (h1 : S₁ᶜ.card = k) (h2 : S₂ᶜ.card = k) {s : Fin L} (hs1 : s ∉ S₁) (hs2 : s ∉ S₂) :
    complRank S₁ h1 hs1 = complRank S₂ h2 hs2 := by
  subst h; rfl

private noncomputable def multiConfig {L N m n : ℕ}
    (multiColors : Fin (m + (L - n)) ↪ Fin N) {x : Fin n → Fin L × Fin m}
    (hx : Function.Injective (Prod.fst ∘ x)) (σ : Equiv.Perm (Fin (L - n)))
    (s : Fin L) : Fin N :=
  if hs : s ∈ occSites x then
    multiColors (Fin.castAdd (L - n) (x ((occEquiv hx).symm ⟨s, hs⟩)).2)
  else
    multiColors (Fin.natAdd m (σ (complRank (occSites x) (card_compl_occSites hx) hs)))

private lemma multiConfig_apply_occ {L N m n : ℕ}
    (multiColors : Fin (m + (L - n)) ↪ Fin N) {x : Fin n → Fin L × Fin m}
    (hx : Function.Injective (Prod.fst ∘ x)) (σ : Equiv.Perm (Fin (L - n))) (a : Fin n) :
    multiConfig multiColors hx σ (x a).1 = multiColors (Fin.castAdd (L - n) (x a).2) := by
  have hs : (x a).1 ∈ occSites x := Finset.mem_image_of_mem (Prod.fst ∘ x) (Finset.mem_univ a)
  have heq : (occEquiv hx).symm ⟨(x a).1, hs⟩ = a :=
    (occEquiv hx).injective (by simp [occEquiv])
  simp [multiConfig, hs, heq]

private lemma multiConfig_apply_compl {L N m n : ℕ}
    (multiColors : Fin (m + (L - n)) ↪ Fin N) {x : Fin n → Fin L × Fin m}
    (hx : Function.Injective (Prod.fst ∘ x)) (σ : Equiv.Perm (Fin (L - n)))
    {s : Fin L} (hs : s ∉ occSites x) :
    multiConfig multiColors hx σ s =
      multiColors (Fin.natAdd m (σ (complRank (occSites x) (card_compl_occSites hx) hs))) := by
  simp [multiConfig, hs]

private lemma multiConfig_injective {L N m n : ℕ}
    (multiColors : Fin (m + (L - n)) ↪ Fin N) {x : Fin n → Fin L × Fin m}
    (hx : Function.Injective (Prod.fst ∘ x)) :
    Function.Injective (multiConfig multiColors hx) := by
  intro σ₁ σ₂ h
  refine Equiv.ext fun k ↦ ?_
  let iso := (occSites x)ᶜ.orderIsoOfFin (card_compl_occSites hx)
  have hs : (iso k).1 ∉ occSites x := Finset.mem_compl.mp (iso k).2
  have hk := congrFun h (iso k).1
  rw [multiConfig_apply_compl multiColors hx σ₁ hs,
    multiConfig_apply_compl multiColors hx σ₂ hs] at hk
  have hk' := Fin.natAdd_injective (L - n) m (multiColors.injective hk)
  change σ₁ (complRank (occSites x) (card_compl_occSites hx) hs) =
    σ₂ (complRank (occSites x) (card_compl_occSites hx) hs) at hk'
  have hcr : complRank (occSites x) (card_compl_occSites hx) hs = k := by
    change iso.symm ⟨(iso k).1, Finset.mem_compl.mpr hs⟩ = k
    exact iso.symm_apply_apply k
  rwa [hcr] at hk'

private lemma orderEmbOfFin_replace_succ {L k : ℕ} [NeZero L] {S S' : Finset (Fin L)}
    (hS : S.card = k) (hS' : S'.card = k) {j : Fin L} (hjlt : (j : ℕ) + 1 < L)
    (hjS : j ∈ S) (hj1S : j + 1 ∉ S) (hmem' : ∀ s, s ∈ S' ↔ (s = j + 1 ∨ (s ∈ S ∧ s ≠ j))) :
    let iso := S.orderIsoOfFin hS
    let r := iso.symm ⟨j, hjS⟩
    ∀ t : Fin k, S'.orderEmbOfFin hS' t = if t = r then j + 1 else S.orderEmbOfFin hS t := by
  intro iso r
  have hjval : ((j + 1 : Fin L) : ℕ) = (j : ℕ) + 1 := Fin.val_add_one_of_lt' hjlt
  have hIr : S.orderEmbOfFin hS r = j := by
    rw [← Finset.coe_orderIsoOfFin_apply]
    exact congrArg Subtype.val (iso.apply_symm_apply ⟨j, hjS⟩)
  have huniq : (fun t ↦ if t = r then j + 1 else S.orderEmbOfFin hS t) =
      S'.orderEmbOfFin hS' := by
    refine Finset.orderEmbOfFin_unique hS' ?_ ?_
    · intro u
      by_cases hu : u = r
      · simp [hu, hmem']
      · simp only [hu, ↓reduceIte, hmem']
        refine Or.inr ⟨Finset.orderEmbOfFin_mem S hS u, fun h ↦ hu ?_⟩
        exact (S.orderEmbOfFin hS).injective (h.trans hIr.symm)
    · intro u₁ u₂ hlt
      have hltI : (S.orderEmbOfFin hS u₁ : ℕ) < (S.orderEmbOfFin hS u₂ : ℕ) :=
        (S.orderEmbOfFin hS).strictMono hlt
      have hne2 : (S.orderEmbOfFin hS u₂ : ℕ) ≠ (j : ℕ) + 1 := fun hv ↦
        hj1S (Fin.ext (hv.trans hjval.symm) ▸ Finset.orderEmbOfFin_mem S hS u₂)
      by_cases hu1 : u₁ = r <;> by_cases hu2 : u₂ = r
      · omega
      · subst hu1; simp only [↓reduceIte, hu2, Fin.lt_def, hjval]; rw [hIr] at hltI; omega
      · subst hu2; simp only [hu1, ↓reduceIte, Fin.lt_def, hjval]; rw [hIr] at hltI; omega
      · simp only [hu1, hu2, ↓reduceIte]; exact (S.orderEmbOfFin hS).strictMono hlt
  exact fun t ↦ (congrFun huniq t).symm

/-- Multi-species background-antisymmetrized fermionic ket $|\mathbf{x}\rangle$ associated with
$n$ active coordinate-color pairs $x : \mathrm{Fin}\, n \to \mathrm{Fin}\, L \times \mathrm{Fin}\,
m$ and $L - n$ distinguishable background colors specified by `multiColors`, vanishing when two
active particles occupy the same lattice site. -/
noncomputable def multiSpeciesKet {L N m n : ℕ}
    (multiColors : Fin (m + (L - n)) ↪ Fin N) (x : Fin n → Fin L × Fin m) :
    SpinChainSpace L N := by
  classical
  exact if hx : Function.Injective (Prod.fst ∘ x) then
    let I := (occSites x).orderEmbOfFin (card_occSites hx)
    ∑ σ : Equiv.Perm (Fin (L - n)),
      ((Equiv.Perm.sign (occPerm hx) : ℂ) * (-1 : ℂ) ^ (∑ a : Fin n, ((I a : ℕ) + 1)) *
        (Equiv.Perm.sign σ : ℂ)) • basisKet (multiConfig multiColors hx σ)
  else 0

private lemma multiSpeciesKet_pos {L N m n : ℕ}
    (multiColors : Fin (m + (L - n)) ↪ Fin N) {x : Fin n → Fin L × Fin m}
    (hx : Function.Injective (Prod.fst ∘ x)) :
    multiSpeciesKet multiColors x =
      ∑ σ : Equiv.Perm (Fin (L - n)),
        ((Equiv.Perm.sign (occPerm hx) : ℂ) *
          (-1 : ℂ) ^ (∑ a : Fin n, (((occSites x).orderEmbOfFin (card_occSites hx) a : ℕ) + 1)) *
          (Equiv.Perm.sign σ : ℂ)) • basisKet (multiConfig multiColors hx σ) := by
  classical
  unfold multiSpeciesKet
  simp [hx]

/-- `multiSpeciesKet` vanishes whenever two active particles share the same lattice site. -/
theorem multiSpeciesKet_of_not_injective {L N m n : ℕ}
    (multiColors : Fin (m + (L - n)) ↪ Fin N) {x : Fin n → Fin L × Fin m}
    (hx : ¬ Function.Injective (Prod.fst ∘ x)) :
    multiSpeciesKet multiColors x = 0 := by
  classical
  unfold multiSpeciesKet
  simp [hx]

/-- Fermionic exchange sign law $|\mathbf{x}\tau\rangle = \mathrm{sgn}(\tau)|\mathbf{x}\rangle$
under any simultaneous permutation $\tau \in \mathfrak{S}_n$ of coordinate-color pairs. -/
theorem multiSpeciesKet_comp_perm {L N m n : ℕ}
    (multiColors : Fin (m + (L - n)) ↪ Fin N) (x : Fin n → Fin L × Fin m)
    (τ : Equiv.Perm (Fin n)) :
    multiSpeciesKet multiColors (x ∘ τ) =
      (Equiv.Perm.sign τ : ℂ) • multiSpeciesKet multiColors x := by
  by_cases hx : Function.Injective (Prod.fst ∘ x)
  · have hxτ : Function.Injective (Prod.fst ∘ (x ∘ τ)) := hx.comp τ.injective
    have hocc : occSites (x ∘ τ) = occSites x := by
      ext s; simp only [occSites, Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
      exact ⟨fun ⟨a, ha⟩ ↦ ⟨τ a, ha⟩, fun ⟨b, hb⟩ ↦ ⟨τ.symm b, by simpa using hb⟩⟩
    have hI : (occSites (x ∘ τ)).orderEmbOfFin (card_occSites hxτ) =
        (occSites x).orderEmbOfFin (card_occSites hx) := by
      ext a; simp [hocc]
    have hπ : occPerm hxτ = occPerm hx * τ :=
      occPerm_eq_of_forall hxτ (occPerm hx * τ) fun a ↦ by
        rw [hI, Equiv.Perm.mul_apply, orderEmb_occPerm_apply hx (τ a)]; rfl
    have hcfg : ∀ σ, multiConfig multiColors hxτ σ = multiConfig multiColors hx σ := by
      intro σ; funext s
      by_cases hs : s ∈ occSites x
      · obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hs
        have hb1 : ((x ∘ τ) (τ.symm b)).1 = (x b).1 := by simp
        have hb2 : ((x ∘ τ) (τ.symm b)).2 = (x b).2 := by simp
        have h1 := multiConfig_apply_occ multiColors hxτ σ (τ.symm b)
        have h2 := multiConfig_apply_occ multiColors hx σ b
        rw [hb1, hb2] at h1
        exact h1.trans h2.symm
      · have hsτ : s ∉ occSites (x ∘ τ) := hocc ▸ hs
        rw [multiConfig_apply_compl multiColors hxτ σ hsτ,
          multiConfig_apply_compl multiColors hx σ hs,
          complRank_congr hocc (card_compl_occSites hxτ) (card_compl_occSites hx) hsτ hs]
    rw [multiSpeciesKet_pos multiColors hxτ, multiSpeciesKet_pos multiColors hx, Finset.smul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hsign : (Equiv.Perm.sign (occPerm hx * τ) : ℂ) =
        (Equiv.Perm.sign (occPerm hx) : ℂ) * (Equiv.Perm.sign τ : ℂ) := by
      rw [map_mul, Units.val_mul, Int.cast_mul]
    rw [hπ, hsign, hI, hcfg σ, smul_smul]
    congr 1; ring
  · have hxτ : ¬ Function.Injective (Prod.fst ∘ (x ∘ τ)) := fun h ↦
      hx fun a b hab ↦ τ.symm.injective (h (by simpa using hab))
    rw [multiSpeciesKet_of_not_injective multiColors hxτ,
      multiSpeciesKet_of_not_injective multiColors hx, smul_zero]

private lemma norm_units_int_cast_complex (u : ℤˣ) : ‖(u : ℂ)‖ = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

/-- Squared norm identity $\|\,|\mathbf{x}\rangle\,\|^2 = (L - n)!$ for injectively placed active
coordinates. -/
theorem normSq_multiSpeciesKet {L N m n : ℕ}
    (multiColors : Fin (m + (L - n)) ↪ Fin N) {x : Fin n → Fin L × Fin m}
    (hx : Function.Injective (Prod.fst ∘ x)) :
    ‖multiSpeciesKet multiColors x‖ ^ 2 = ((L - n).factorial : ℝ) := by
  rw [multiSpeciesKet_pos multiColors hx, norm_sq_eq_re_inner (𝕜 := ℂ), sum_inner]
  simp_rw [inner_sum, inner_smul_left, inner_smul_right, inner_basisKet,
    (multiConfig_injective multiColors hx).eq_iff]
  have hterm : ∀ σ : Equiv.Perm (Fin (L - n)),
      (starRingEnd ℂ
        ((Equiv.Perm.sign (occPerm hx) : ℂ) *
          (-1 : ℂ) ^ (∑ a : Fin n, (((occSites x).orderEmbOfFin (card_occSites hx) a : ℕ) + 1)) *
          (Equiv.Perm.sign σ : ℂ)) *
        ((Equiv.Perm.sign (occPerm hx) : ℂ) *
          (-1 : ℂ) ^ (∑ a : Fin n, (((occSites x).orderEmbOfFin (card_occSites hx) a : ℕ) + 1)) *
          (Equiv.Perm.sign σ : ℂ))) = 1 := fun σ ↦ by
    have hs1 : (Equiv.Perm.sign (occPerm hx) : ℂ) * (Equiv.Perm.sign (occPerm hx) : ℂ) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign (occPerm hx)) with h | h <;> simp [h]
    have hs2 : (Equiv.Perm.sign σ : ℂ) * (Equiv.Perm.sign σ : ℂ) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    have hp : ((-1 : ℂ) ^ (∑ a : Fin n,
        (((occSites x).orderEmbOfFin (card_occSites hx) a : ℕ) + 1))) *
        ((-1 : ℂ) ^ (∑ a : Fin n,
        (((occSites x).orderEmbOfFin (card_occSites hx) a : ℕ) + 1))) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    simp only [map_mul, map_pow, map_neg, map_one, map_intCast]
    calc ((Equiv.Perm.sign (occPerm hx) : ℂ) *
          (-1 : ℂ) ^ (∑ a : Fin n, (((occSites x).orderEmbOfFin (card_occSites hx) a : ℕ) + 1)) *
          (Equiv.Perm.sign σ : ℂ)) *
          ((Equiv.Perm.sign (occPerm hx) : ℂ) *
          (-1 : ℂ) ^ (∑ a : Fin n, (((occSites x).orderEmbOfFin (card_occSites hx) a : ℕ) + 1)) *
          (Equiv.Perm.sign σ : ℂ))
        = ((Equiv.Perm.sign (occPerm hx) : ℂ) * (Equiv.Perm.sign (occPerm hx) : ℂ)) *
          (((-1 : ℂ) ^ (∑ a : Fin n,
            (((occSites x).orderEmbOfFin (card_occSites hx) a : ℕ) + 1))) *
            ((-1 : ℂ) ^ (∑ a : Fin n,
            (((occSites x).orderEmbOfFin (card_occSites hx) a : ℕ) + 1)))) *
          ((Equiv.Perm.sign σ : ℂ) * (Equiv.Perm.sign σ : ℂ)) := by ring
      _ = 1 := by rw [hs1, hp, hs2, mul_one, mul_one]
  have hdiag : ∀ σ₁ : Equiv.Perm (Fin (L - n)),
      (∑ σ₂ : Equiv.Perm (Fin (L - n)),
        (starRingEnd ℂ
          ((Equiv.Perm.sign (occPerm hx) : ℂ) *
            (-1 : ℂ) ^ (∑ a : Fin n, (((occSites x).orderEmbOfFin (card_occSites hx) a : ℕ) + 1)) *
            (Equiv.Perm.sign σ₁ : ℂ)) *
          (((Equiv.Perm.sign (occPerm hx) : ℂ) *
            (-1 : ℂ) ^ (∑ a : Fin n, (((occSites x).orderEmbOfFin (card_occSites hx) a : ℕ) + 1)) *
            (Equiv.Perm.sign σ₂ : ℂ)) *
            if σ₁ = σ₂ then (1 : ℂ) else 0))) = 1 := fun σ₁ ↦ by
    rw [Finset.sum_eq_single σ₁]
    · simp only [↓reduceIte, mul_one]; exact hterm σ₁
    · intro σ₂ _ hne; simp [hne.symm]
    · intro habs; exact False.elim (habs (Finset.mem_univ σ₁))
  simp_rw [hdiag, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  rfl

/-- For injectively placed active coordinates, `multiSpeciesKet multiColors x` is nonzero. -/
theorem multiSpeciesKet_ne_zero {L N m n : ℕ}
    (multiColors : Fin (m + (L - n)) ↪ Fin N) {x : Fin n → Fin L × Fin m}
    (hx : Function.Injective (Prod.fst ∘ x)) :
    multiSpeciesKet multiColors x ≠ 0 := by
  intro h0
  have hns := normSq_multiSpeciesKet multiColors hx
  rw [h0, norm_zero, sq, mul_zero] at hns
  exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (L - n)) hns.symm

/-- Sector wave-function antisymmetry condition $\psi_{\tau^{-1} Q}(\mathbf{x}\tau) =
\mathrm{sgn}(\tau)\psi_Q(\mathbf{x})$ across coordinate sectors $Q \in \mathfrak{S}_n$. -/
def IsSectorAntisymmetric {L m n : ℕ}
    (ψ : Equiv.Perm (Fin n) → (Fin n → Fin L × Fin m) → ℂ) : Prop :=
  ∀ (Q τ : Equiv.Perm (Fin n)) (x : Fin n → Fin L × Fin m),
    ψ (τ⁻¹ * Q) (x ∘ τ) = (Equiv.Perm.sign τ : ℂ) * ψ Q x

/-- Unfolded characterization of `IsSectorAntisymmetric`. -/
theorem IsSectorAntisymmetric_def {L m n : ℕ}
    (ψ : Equiv.Perm (Fin n) → (Fin n → Fin L × Fin m) → ℂ) :
    IsSectorAntisymmetric ψ ↔
      ∀ (Q τ : Equiv.Perm (Fin n)) (x : Fin n → Fin L × Fin m),
        ψ (τ⁻¹ * Q) (x ∘ τ) = (Equiv.Perm.sign τ : ℂ) * ψ Q x := by
  rfl

/-- Under `IsSectorAntisymmetric ψ`, the sector-summed state $\sum_{Q \in \mathfrak{S}_n}
\psi_Q(\mathbf{x})|\mathbf{x}\rangle$ is invariant under any simultaneous particle relabeling
$\mathbf{x} \mapsto \mathbf{x}\tau$. -/
theorem sectorKetSum_comp_perm {L N m n : ℕ}
    (multiColors : Fin (m + (L - n)) ↪ Fin N)
    {ψ : Equiv.Perm (Fin n) → (Fin n → Fin L × Fin m) → ℂ}
    (hψ : IsSectorAntisymmetric ψ) (x : Fin n → Fin L × Fin m) (τ : Equiv.Perm (Fin n)) :
    (∑ Q : Equiv.Perm (Fin n), ψ Q (x ∘ τ) • multiSpeciesKet multiColors (x ∘ τ)) =
      ∑ Q : Equiv.Perm (Fin n), ψ Q x • multiSpeciesKet multiColors x := by
  refine (Fintype.sum_equiv (Equiv.mulLeft τ⁻¹) _ _ fun Q ↦ ?_).symm
  have harg : (Equiv.mulLeft τ⁻¹) Q = τ⁻¹ * Q := rfl
  have hsq : (Equiv.Perm.sign τ : ℂ) * (Equiv.Perm.sign τ : ℂ) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
  have hcoeff : (Equiv.Perm.sign τ : ℂ) * ψ Q x * (Equiv.Perm.sign τ : ℂ) = ψ Q x := by
    calc (Equiv.Perm.sign τ : ℂ) * ψ Q x * (Equiv.Perm.sign τ : ℂ)
        = ((Equiv.Perm.sign τ : ℂ) * (Equiv.Perm.sign τ : ℂ)) * ψ Q x := by ring
      _ = ψ Q x := by rw [hsq, one_mul]
  rw [harg, hψ Q τ x, multiSpeciesKet_comp_perm, smul_smul, hcoeff]

/-- Exchanges only the species components of slots $a$ and $b$ in $x$, keeping all lattice sites
fixed. -/
def swapColorsAt {L m n : ℕ} (a b : Fin n)
    (x : Fin n → Fin L × Fin m) : Fin n → Fin L × Fin m :=
  Function.update (Function.update x a ((x a).1, (x b).2)) b ((x b).1, (x a).2)

/-- Unfolded formula for `swapColorsAt`. -/
theorem swapColorsAt_def {L m n : ℕ} (a b : Fin n) (x : Fin n → Fin L × Fin m) :
    swapColorsAt a b x =
      Function.update (Function.update x a ((x a).1, (x b).2)) b ((x b).1, (x a).2) := by
  rfl

/-- Exchanges only the lattice coordinates of slots $a$ and $b$ in $x$, keeping each slot's
species index fixed. -/
def swapPositionsAt {L m n : ℕ} (a b : Fin n)
    (x : Fin n → Fin L × Fin m) : Fin n → Fin L × Fin m :=
  Function.update (Function.update x a ((x b).1, (x a).2)) b ((x a).1, (x b).2)

/-- Unfolded formula for `swapPositionsAt`. -/
theorem swapPositionsAt_def {L m n : ℕ} (a b : Fin n) (x : Fin n → Fin L × Fin m) :
    swapPositionsAt a b x =
      Function.update (Function.update x a ((x b).1, (x a).2)) b ((x a).1, (x b).2) := by
  rfl

/-- Swapping colors at distinct slots $a \ne b$ coincides with swapping positions followed by the
slot transposition $\mathrm{swap}(a, b)$. -/
theorem swapColorsAt_eq_swapPositionsAt_comp_swap {L m n : ℕ} {a b : Fin n} (hab : a ≠ b)
    (x : Fin n → Fin L × Fin m) :
    swapColorsAt a b x = swapPositionsAt a b x ∘ Equiv.swap a b := by
  funext k
  rcases eq_or_ne k a with rfl | hka
  · simp [swapColorsAt, swapPositionsAt, Function.update_of_ne hab]
  · rcases eq_or_ne k b with rfl | hkb
    · simp [swapColorsAt, swapPositionsAt, Function.update_of_ne hab]
    · simp [swapColorsAt, swapPositionsAt, hka, hkb, Equiv.swap_apply_of_ne_of_ne hka hkb]

/-- Empty-bond transposition action $P_{j,j+1}|\mathbf{x}\rangle = -|\mathbf{x}\rangle$ when
neither $j$ nor $j + 1$ is occupied by an active particle and $j \ne j + 1$. -/
theorem transpositionOp_multiSpeciesKet_empty {L N m n : ℕ} [NeZero L]
    (multiColors : Fin (m + (L - n)) ↪ Fin N) (x : Fin n → Fin L × Fin m)
    {j : Fin L} (hjne : j ≠ j + 1) (hj : ∀ a, (x a).1 ≠ j) (hj1 : ∀ a, (x a).1 ≠ j + 1) :
    transpositionOp L N j (multiSpeciesKet multiColors x) = -multiSpeciesKet multiColors x := by
  by_cases hx : Function.Injective (Prod.fst ∘ x)
  · have hjm : j ∉ occSites x := by simp [occSites, hj]
    have hj1m : j + 1 ∉ occSites x := by simp [occSites, hj1]
    let k₁ := complRank (occSites x) (card_compl_occSites hx) hjm
    let k₂ := complRank (occSites x) (card_compl_occSites hx) hj1m
    have hk12 : k₁ ≠ k₂ := fun hk ↦ hjne (congrArg Subtype.val
      (((occSites x)ᶜ.orderIsoOfFin (card_compl_occSites hx)).symm.injective hk))
    have hcfg : ∀ σ, multiConfig multiColors hx σ ∘ Equiv.swap j (j + 1) =
        multiConfig multiColors hx (σ * Equiv.swap k₁ k₂) := by
      intro σ; funext s
      by_cases hs : s ∈ occSites x
      · have hsj : s ≠ j := fun h ↦ hjm (h ▸ hs)
        have hsj1 : s ≠ j + 1 := fun h ↦ hj1m (h ▸ hs)
        obtain ⟨a, _, hsa⟩ := Finset.mem_image.mp hs
        have hsa' : (x a).1 = s := hsa
        rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hsj hsj1, ← hsa',
          multiConfig_apply_occ, multiConfig_apply_occ]
      · rcases eq_or_ne s j with rfl | hsj
        · simp [multiConfig_apply_compl multiColors hx _ hjm,
            multiConfig_apply_compl multiColors hx _ hj1m, k₁, k₂]
        · rcases eq_or_ne s (j + 1) with rfl | hsj1
          · simp [multiConfig_apply_compl multiColors hx _ hjm,
              multiConfig_apply_compl multiColors hx _ hj1m, k₁, k₂]
          · have hsk1 : complRank (occSites x) (card_compl_occSites hx) hs ≠ k₁ := fun h ↦
              hsj (congrArg Subtype.val
                (((occSites x)ᶜ.orderIsoOfFin (card_compl_occSites hx)).symm.injective h))
            have hsk2 : complRank (occSites x) (card_compl_occSites hx) hs ≠ k₂ := fun h ↦
              hsj1 (congrArg Subtype.val
                (((occSites x)ᶜ.orderIsoOfFin (card_compl_occSites hx)).symm.injective h))
            simp [Equiv.swap_apply_of_ne_of_ne hsj hsj1,
              multiConfig_apply_compl multiColors hx _ hs,
              Equiv.swap_apply_of_ne_of_ne hsk1 hsk2]
    rw [multiSpeciesKet_pos multiColors hx, map_sum, ← Finset.sum_neg_distrib]
    simp only [map_smul, transpositionOp_basisKet, hcfg]
    refine Fintype.sum_equiv (Equiv.mulRight (Equiv.swap k₁ k₂)) _ _ fun σ ↦ ?_
    have hmul : (Equiv.mulRight (Equiv.swap k₁ k₂)) σ = σ * Equiv.swap k₁ k₂ := rfl
    have hsign : (Equiv.Perm.sign (σ * Equiv.swap k₁ k₂) : ℂ) = -(Equiv.Perm.sign σ : ℂ) := by
      rw [map_mul, Equiv.Perm.sign_swap hk12]; simp
    rw [hmul]
    simp only [mul_assoc, ← neg_smul]
    congr 1; rw [hsign]; ring
  · simp [multiSpeciesKet_of_not_injective multiColors hx]

/-- Empty-bond diagonal anisotropy action $C_{j,j+1}|\mathbf{x}\rangle = 0$ when neither $j$ nor
$j + 1$ is occupied by an active particle and $j \ne j + 1$. -/
theorem anisotropyOp_multiSpeciesKet_empty {L N m n : ℕ} [NeZero L]
    (multiColors : Fin (m + (L - n)) ↪ Fin N) (x : Fin n → Fin L × Fin m)
    {j : Fin L} (hjne : j ≠ j + 1) (hj : ∀ a, (x a).1 ≠ j) (hj1 : ∀ a, (x a).1 ≠ j + 1) :
    anisotropyOp L N j (multiSpeciesKet multiColors x) = 0 := by
  by_cases hx : Function.Injective (Prod.fst ∘ x)
  · have hjm : j ∉ occSites x := by simp [occSites, hj]
    have hj1m : j + 1 ∉ occSites x := by simp [occSites, hj1]
    have hk12 : complRank (occSites x) (card_compl_occSites hx) hjm ≠
        complRank (occSites x) (card_compl_occSites hx) hj1m := fun hk ↦
      hjne (congrArg Subtype.val
        (((occSites x)ᶜ.orderIsoOfFin (card_compl_occSites hx)).symm.injective hk))
    rw [multiSpeciesKet_pos multiColors hx, map_sum]
    refine Finset.sum_eq_zero fun σ _ ↦ ?_
    have hneq : multiConfig multiColors hx σ j ≠ multiConfig multiColors hx σ (j + 1) := by
      intro hc
      rw [multiConfig_apply_compl multiColors hx σ hjm,
        multiConfig_apply_compl multiColors hx σ hj1m] at hc
      exact hk12 (σ.injective (Fin.natAdd_injective (L - n) m (multiColors.injective hc)))
    rw [map_smul, anisotropyOp_basisKet, ite_eq_right hneq, smul_zero]
  · simp [multiSpeciesKet_of_not_injective multiColors hx]

/-- Interior single-particle hopping identity $P_{j,j+1}|\mathbf{x}\rangle =
-|\mathbf{x}[a \mapsto (j+1, c_a)]\rangle$ when active particle $a$ sits at $j$, $j + 1$ is empty,
and $(j : \mathbb{N}) + 1 < L$. -/
theorem transpositionOp_multiSpeciesKet_hop {L N m n : ℕ} [NeZero L]
    (multiColors : Fin (m + (L - n)) ↪ Fin N) {x : Fin n → Fin L × Fin m}
    (hx : Function.Injective (Prod.fst ∘ x)) {j : Fin L} {a : Fin n}
    (hjlt : (j : ℕ) + 1 < L) (hxa : (x a).1 = j) (hj1 : ∀ b, (x b).1 ≠ j + 1) :
    transpositionOp L N j (multiSpeciesKet multiColors x) =
      -multiSpeciesKet multiColors (Function.update x a (j + 1, (x a).2)) := by
  let x' := Function.update x a (j + 1, (x a).2)
  have hjval : ((j + 1 : Fin L) : ℕ) = (j : ℕ) + 1 := Fin.val_add_one_of_lt' hjlt
  have hjne : j ≠ j + 1 := fun h ↦ by have hv := congrArg Fin.val h; omega
  have hx' : Function.Injective (Prod.fst ∘ x') := by
    intro b₁ b₂ hb
    rcases eq_or_ne b₁ a with hb1_eq | hb1 <;> rcases eq_or_ne b₂ a with hb2_eq | hb2
    · exact hb1_eq.trans hb2_eq.symm
    · simp only [Function.comp_apply, x', hb1_eq, Function.update_self,
        Function.update_of_ne hb2] at hb
      exact absurd hb.symm (hj1 b₂)
    · simp only [Function.comp_apply, x', hb2_eq, Function.update_self,
        Function.update_of_ne hb1] at hb
      exact absurd hb (hj1 b₁)
    · simp only [Function.comp_apply, x', Function.update_of_ne hb1,
        Function.update_of_ne hb2] at hb
      exact hx hb
  have hjS : j ∈ occSites x := hxa ▸ Finset.mem_image_of_mem (Prod.fst ∘ x) (Finset.mem_univ a)
  have hj1S : j + 1 ∉ occSites x := by simp [occSites, hj1]
  have hmemS' : ∀ s, s ∈ occSites x' ↔ (s = j + 1 ∨ (s ∈ occSites x ∧ s ≠ j)) := by
    intro s; constructor
    · intro hs; obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hs
      rcases eq_or_ne b a with rfl | hba
      · simp [x'] at hb; exact Or.inl hb.symm
      · simp only [Function.comp_apply, x', Function.update_of_ne hba] at hb
        exact Or.inr ⟨Finset.mem_image.mpr ⟨b, Finset.mem_univ b, hb⟩,
          fun hsj ↦ hba (hx (hb.trans (hsj.trans hxa.symm)))⟩
    · rintro (rfl | ⟨hs, hsj⟩)
      · exact Finset.mem_image.mpr ⟨a, Finset.mem_univ a, by simp [x']⟩
      · obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hs
        have hba : b ≠ a := fun h ↦ hsj (hb.symm.trans (h ▸ hxa))
        rw [← (hb : (x b).1 = s)]
        exact Finset.mem_image.mpr ⟨b, Finset.mem_univ b, by simp [x', hba]⟩
  let I := (occSites x).orderEmbOfFin (card_occSites hx)
  let I' := (occSites x').orderEmbOfFin (card_occSites hx')
  let r := ((occSites x).orderIsoOfFin (card_occSites hx)).symm ⟨j, hjS⟩
  have hIr : I r = j := by
    rw [← Finset.coe_orderIsoOfFin_apply]
    exact congrArg Subtype.val (((occSites x).orderIsoOfFin (card_occSites hx)).apply_symm_apply
      ⟨j, hjS⟩)
  have hr_eq : r = occPerm hx a :=
    I.injective (hIr.trans (hxa.symm.trans (orderEmb_occPerm_apply hx a).symm))
  have hI' := orderEmbOfFin_replace_succ (card_occSites hx) (card_occSites hx') hjlt hjS hj1S hmemS'
  have hπ' : occPerm hx' = occPerm hx := occPerm_eq_of_forall hx' (occPerm hx) fun b ↦ by
    rcases eq_or_ne b a with hb_eq | hba
    · rw [hb_eq, ← hr_eq, hI' r]
      change (if r = r then j + 1 else _) = (x' a).1
      rw [ite_eq_left rfl]; simp [x']
    · have hne : occPerm hx b ≠ r := hr_eq ▸ fun h ↦ hba ((occPerm hx).injective h)
      rw [hI' (occPerm hx b)]
      change (if occPerm hx b = r then j + 1 else I (occPerm hx b)) = (x' b).1
      rw [ite_eq_right hne, orderEmb_occPerm_apply hx b]; simp [x', hba]
  have hsum : (∑ t : Fin n, ((I' t : ℕ) + 1)) = (∑ t : Fin n, ((I t : ℕ) + 1)) + 1 := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ r),
      ← Finset.sum_erase_add Finset.univ (fun t ↦ (I t : ℕ) + 1) (Finset.mem_univ r)]
    have heq : ∑ t ∈ Finset.univ.erase r, ((I' t : ℕ) + 1) =
        ∑ t ∈ Finset.univ.erase r, ((I t : ℕ) + 1) :=
      Finset.sum_congr rfl fun t ht ↦ by
        have htne : t ≠ r := Finset.ne_of_mem_erase ht
        have h0 := hI' t
        change I' t = if t = r then j + 1 else I t at h0
        rw [h0, ite_eq_right htne]
    have hI'r : I' r = j + 1 := by
      have h0 := hI' r
      change I' r = if r = r then j + 1 else I r at h0
      rw [h0, ite_eq_left rfl]
    rw [heq, hI'r, hIr, hjval]; omega
  have hjC' : j ∈ (occSites x')ᶜ := Finset.mem_compl.mpr fun hm ↦ by
    rcases (hmemS' j).mp hm with h | ⟨_, h⟩
    · exact hjne h
    · exact h rfl
  have hj1C' : j + 1 ∉ (occSites x')ᶜ := by simp [hmemS']
  have hmemC : ∀ s, s ∈ (occSites x)ᶜ ↔ (s = j + 1 ∨ (s ∈ (occSites x')ᶜ ∧ s ≠ j)) := by
    intro s; simp only [Finset.mem_compl, hmemS']
    by_cases hsj : s = j
    · subst hsj; simp [hjne, hjS]
    · by_cases hsj1 : s = j + 1 <;> simp [hsj, hsj1, hj1S]
  have hcEmb := orderEmbOfFin_replace_succ (card_compl_occSites hx') (card_compl_occSites hx)
    hjlt hjC' hj1C' hmemC
  have hcfg : ∀ σ, multiConfig multiColors hx σ ∘ Equiv.swap j (j + 1) =
      multiConfig multiColors hx' σ := by
    intro σ; funext s
    let cIso := (occSites x)ᶜ.orderIsoOfFin (card_compl_occSites hx)
    let cIso' := (occSites x')ᶜ.orderIsoOfFin (card_compl_occSites hx')
    let k₀ := cIso'.symm ⟨j, hjC'⟩
    rcases eq_or_ne s j with hs_eq | hsj
    · rw [hs_eq, Function.comp_apply, Equiv.swap_apply_left]
      rw [multiConfig_apply_compl multiColors hx σ hj1S,
        multiConfig_apply_compl multiColors hx' σ (Finset.mem_compl.mp hjC')]
      congr 3
      have hk0 := hcEmb k₀
      change ((occSites x)ᶜ.orderEmbOfFin (card_compl_occSites hx)) k₀ =
        if k₀ = k₀ then j + 1 else _ at hk0
      rw [ite_eq_left rfl] at hk0
      change cIso.symm ⟨j + 1, Finset.mem_compl.mpr hj1S⟩ = k₀
      exact cIso.symm_apply_eq.mpr (Subtype.ext (by
        rw [Finset.coe_orderIsoOfFin_apply]; exact hk0.symm))
    · rcases eq_or_ne s (j + 1) with hs_eq | hsj1
      · rw [hs_eq, Function.comp_apply, Equiv.swap_apply_right]
        have hx'a : (x' a).1 = j + 1 := by simp [x']
        have h1 := multiConfig_apply_occ multiColors hx σ a
        have h2 := multiConfig_apply_occ multiColors hx' σ a
        rw [hxa] at h1; rw [hx'a] at h2
        rw [h1, h2]; simp [x']
      · simp only [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hsj hsj1]
        by_cases hs : s ∈ occSites x
        · obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hs
          have hba : b ≠ a := fun h ↦ hsj (h ▸ hxa)
          have hx'b : x' b = x b := by simp [x', hba]
          change multiConfig multiColors hx σ (x b).1 = multiConfig multiColors hx' σ (x b).1
          rw [multiConfig_apply_occ multiColors hx σ b, ← hx'b,
            multiConfig_apply_occ multiColors hx' σ b]
        · have hs' : s ∉ occSites x' := fun hm ↦
            (hmemS' s).mp hm |>.elim hsj1 fun h ↦ hs h.1
          rw [multiConfig_apply_compl multiColors hx σ hs,
            multiConfig_apply_compl multiColors hx' σ hs']
          congr 3
          let k := cIso'.symm ⟨s, Finset.mem_compl.mpr hs'⟩
          have hkk0 : k ≠ k₀ := fun h ↦ hsj (congrArg Subtype.val (cIso'.symm.injective h))
          have hk := hcEmb k
          change ((occSites x)ᶜ.orderEmbOfFin (card_compl_occSites hx)) k =
            if k = k₀ then j + 1 else ((occSites x')ᶜ.orderEmbOfFin (card_compl_occSites hx')) k
            at hk
          rw [ite_eq_right hkk0] at hk
          have hks : ((occSites x')ᶜ.orderEmbOfFin (card_compl_occSites hx')) k = s := by
            rw [← Finset.coe_orderIsoOfFin_apply]
            exact congrArg Subtype.val (cIso'.apply_symm_apply ⟨s, Finset.mem_compl.mpr hs'⟩)
          rw [hks] at hk
          change cIso.symm ⟨s, Finset.mem_compl.mpr hs⟩ = k
          exact cIso.symm_apply_eq.mpr (Subtype.ext (by
            rw [Finset.coe_orderIsoOfFin_apply]; exact hk.symm))
  rw [multiSpeciesKet_pos multiColors hx, multiSpeciesKet_pos multiColors hx',
    map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [map_smul, transpositionOp_basisKet, hcfg σ, hπ', ← neg_smul]
  congr 1; change _ * (-1 : ℂ) ^ (∑ t, ((I t : ℕ) + 1)) * _ =
    -(_ * (-1 : ℂ) ^ (∑ t, ((I' t : ℕ) + 1)) * _)
  rw [hsum, pow_add, pow_one]; ring

/-- Single-particle bond diagonal anisotropy action $C_{j,j+1}|\mathbf{x}\rangle = 0$ when $j$ is
occupied by active particle $a$ and $j + 1$ is occupied by the background. -/
theorem anisotropyOp_multiSpeciesKet_hop {L N m n : ℕ} [NeZero L]
    (multiColors : Fin (m + (L - n)) ↪ Fin N) (x : Fin n → Fin L × Fin m)
    {j : Fin L} {a : Fin n} (hxa : (x a).1 = j) (hj1 : ∀ b, (x b).1 ≠ j + 1) :
    anisotropyOp L N j (multiSpeciesKet multiColors x) = 0 := by
  by_cases hx : Function.Injective (Prod.fst ∘ x)
  · have hj1_compl : j + 1 ∉ occSites x := by simp [occSites, hj1]
    rw [multiSpeciesKet_pos multiColors hx, map_sum]
    refine Finset.sum_eq_zero fun σ _ ↦ ?_
    have hneq : multiConfig multiColors hx σ j ≠ multiConfig multiColors hx σ (j + 1) := by
      intro hcol
      have h1 := multiConfig_apply_occ multiColors hx σ a
      have h2 := multiConfig_apply_compl multiColors hx σ hj1_compl
      rw [hxa] at h1; rw [h1, h2] at hcol
      have hv := congrArg Fin.val (multiColors.injective hcol); simp at hv; omega
    rw [map_smul, anisotropyOp_basisKet, ite_eq_right hneq, smul_zero]
  · simp [multiSpeciesKet_of_not_injective multiColors hx]

/-- Adjacent-particle bond transposition action $P_{j,j+1}|\mathbf{x}\rangle =
|\mathrm{swapColorsAt}\, a\, b\, \mathbf{x}\rangle$ when active particles $a$ and $b$ sit at $j$
and $j + 1$ with $j \ne j + 1$. -/
theorem transpositionOp_multiSpeciesKet_adj_swapColors {L N m n : ℕ} [NeZero L]
    (multiColors : Fin (m + (L - n)) ↪ Fin N) (x : Fin n → Fin L × Fin m)
    {j : Fin L} {a b : Fin n} (hjne : j ≠ j + 1) (hxa : (x a).1 = j) (hxb : (x b).1 = j + 1) :
    transpositionOp L N j (multiSpeciesKet multiColors x) =
      multiSpeciesKet multiColors (swapColorsAt a b x) := by
  have hab : a ≠ b := fun h ↦ hjne (hxa.symm.trans (h ▸ hxb))
  have hfst : Prod.fst ∘ swapColorsAt a b x = Prod.fst ∘ x := by
    funext k; rcases eq_or_ne k a with rfl | hka
    · simp [swapColorsAt, Function.update_of_ne hab]
    · rcases eq_or_ne k b with rfl | hkb
      · simp [swapColorsAt]
      · simp [swapColorsAt, hka, hkb]
  by_cases hx : Function.Injective (Prod.fst ∘ x)
  · have hx' : Function.Injective (Prod.fst ∘ swapColorsAt a b x) := hfst ▸ hx
    have hocc : occSites (swapColorsAt a b x) = occSites x := by simp [occSites, hfst]
    have hI : (occSites (swapColorsAt a b x)).orderEmbOfFin (card_occSites hx') =
        (occSites x).orderEmbOfFin (card_occSites hx) := by ext t; simp [hocc]
    have hπ : occPerm hx' = occPerm hx := occPerm_eq_of_forall hx' (occPerm hx) fun k ↦ by
      rw [hI, orderEmb_occPerm_apply hx k]; exact (congrFun hfst k).symm
    have hcfg : ∀ σ, multiConfig multiColors hx σ ∘ Equiv.swap j (j + 1) =
        multiConfig multiColors hx' σ := by
      intro σ; funext s
      rcases eq_or_ne s j with hs_eq | hsj
      · rw [hs_eq, Function.comp_apply, Equiv.swap_apply_left]
        have hx'a : (swapColorsAt a b x a).1 = j := by simp [swapColorsAt, hab, hxa]
        have h1 := multiConfig_apply_occ multiColors hx σ b
        have h2 := multiConfig_apply_occ multiColors hx' σ a
        rw [hxb] at h1; rw [hx'a] at h2
        rw [h1, h2]; simp [swapColorsAt, hab]
      · rcases eq_or_ne s (j + 1) with hs_eq | hsj1
        · rw [hs_eq, Function.comp_apply, Equiv.swap_apply_right]
          have hx'b : (swapColorsAt a b x b).1 = j + 1 := by simp [swapColorsAt, hxb]
          have h1 := multiConfig_apply_occ multiColors hx σ a
          have h2 := multiConfig_apply_occ multiColors hx' σ b
          rw [hxa] at h1; rw [hx'b] at h2
          rw [h1, h2]; simp [swapColorsAt]
        · simp only [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hsj hsj1]
          by_cases hs : s ∈ occSites x
          · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hs
            have hka : k ≠ a := fun h ↦ hsj (h ▸ hxa)
            have hkb : k ≠ b := fun h ↦ hsj1 (h ▸ hxb)
            have hx'k : swapColorsAt a b x k = x k := by simp [swapColorsAt, hka, hkb]
            change multiConfig multiColors hx σ (x k).1 = multiConfig multiColors hx' σ (x k).1
            rw [multiConfig_apply_occ multiColors hx σ k, ← hx'k,
              multiConfig_apply_occ multiColors hx' σ k]
          · have hs' : s ∉ occSites (swapColorsAt a b x) := hocc ▸ hs
            rw [multiConfig_apply_compl multiColors hx σ hs,
              multiConfig_apply_compl multiColors hx' σ hs',
              complRank_congr hocc.symm (card_compl_occSites hx) (card_compl_occSites hx') hs hs']
    rw [multiSpeciesKet_pos multiColors hx, multiSpeciesKet_pos multiColors hx', map_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp [map_smul, transpositionOp_basisKet, hcfg σ, hπ, hI]
  · have hx' : ¬ Function.Injective (Prod.fst ∘ swapColorsAt a b x) := hfst ▸ hx
    simp [multiSpeciesKet_of_not_injective multiColors hx,
      multiSpeciesKet_of_not_injective multiColors hx']

/-- Adjacent-particle bond transposition action $P_{j,j+1}|\mathbf{x}\rangle =
-|\mathrm{swapPositionsAt}\, a\, b\, \mathbf{x}\rangle$ exchanging coordinates while keeping slot
species fixed. -/
theorem transpositionOp_multiSpeciesKet_adj_swapPositions {L N m n : ℕ} [NeZero L]
    (multiColors : Fin (m + (L - n)) ↪ Fin N) (x : Fin n → Fin L × Fin m)
    {j : Fin L} {a b : Fin n} (hjne : j ≠ j + 1) (hxa : (x a).1 = j) (hxb : (x b).1 = j + 1) :
    transpositionOp L N j (multiSpeciesKet multiColors x) =
      -multiSpeciesKet multiColors (swapPositionsAt a b x) := by
  have hab : a ≠ b := fun h ↦ hjne (hxa.symm.trans (h ▸ hxb))
  rw [transpositionOp_multiSpeciesKet_adj_swapColors multiColors x hjne hxa hxb,
    swapColorsAt_eq_swapPositionsAt_comp_swap hab, multiSpeciesKet_comp_perm,
    Equiv.Perm.sign_swap hab]; simp

/-- Adjacent-particle bond diagonal anisotropy action $C_{j,j+1}|\mathbf{x}\rangle =
\delta_{c_a, c_b}|\mathbf{x}\rangle$ when active particles $a$ and $b$ occupy $j$ and $j + 1$. -/
theorem anisotropyOp_multiSpeciesKet_adj {L N m n : ℕ} [NeZero L]
    (multiColors : Fin (m + (L - n)) ↪ Fin N) (x : Fin n → Fin L × Fin m)
    {j : Fin L} {a b : Fin n} (hxa : (x a).1 = j) (hxb : (x b).1 = j + 1) :
    anisotropyOp L N j (multiSpeciesKet multiColors x) =
      if (x a).2 = (x b).2 then multiSpeciesKet multiColors x else 0 := by
  by_cases hx : Function.Injective (Prod.fst ∘ x)
  · rw [multiSpeciesKet_pos multiColors hx, map_sum]
    have h1 := fun σ ↦ multiConfig_apply_occ multiColors hx σ a
    have h2 := fun σ ↦ multiConfig_apply_occ multiColors hx σ b
    simp_rw [hxa] at h1; simp_rw [hxb] at h2
    by_cases hcol : (x a).2 = (x b).2
    · rw [ite_eq_left hcol]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      have heq : multiConfig multiColors hx σ j = multiConfig multiColors hx σ (j + 1) := by
        rw [h1 σ, h2 σ, hcol]
      rw [map_smul, anisotropyOp_basisKet, ite_eq_left heq]
    · rw [ite_eq_right hcol]
      refine Finset.sum_eq_zero fun σ _ ↦ ?_
      have hneq : multiConfig multiColors hx σ j ≠ multiConfig multiColors hx σ (j + 1) := by
        intro hc
        rw [h1 σ, h2 σ] at hc
        exact hcol (Fin.castAdd_injective m (L - n) (multiColors.injective hc))
      rw [map_smul, anisotropyOp_basisKet, ite_eq_right hneq, smul_zero]
  · simp [multiSpeciesKet_of_not_injective multiColors hx]

end Papers.arxiv_2205_03425

end
