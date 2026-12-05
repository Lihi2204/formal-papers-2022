module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikken Prima Puspita, Indah Emilia
   Wijayanti, Budi Surodjo, "Continuous Comodules", arXiv:2204.03220,
   https://arxiv.org/abs/2204.03220v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2204_03220.Defs

/-!
# Essential Subcomodules and Continuous Comodules (`arXiv:2204.03220v1`)

Section 3 (*Essential Subcomodules and Continuous Comodules*) of Nikken Prima Puspita,
Indah Emilia Wijayanti, and Budi Surodjo, *Continuous Comodules* (`arXiv:2204.03220v1`,
`Continuous_Comodules.tex`, lines 288–418), formalized under standard
Lean axioms strictly inside `namespace Papers.arxiv_2204_03220`: essential, closed, and closure
subcomodules, transitivity of essential extensions,
closures, closed relative complements, and Tuganbaev closed enlargements,
conditions `(CM₁)–(CM₃)` and CS / continuous / quasi-continuous comodules,
and idempotent endomorphism extension.

## Main declarations

* `Papers.arxiv_2204_03220.coe_eq_singleton_zero`,
  `Papers.arxiv_2204_03220.inter_coe_eq_singleton_zero_iff`,
  `Papers.arxiv_2204_03220.isEssential_iff_inter_ne_singleton_zero`,
  `Papers.arxiv_2204_03220.isEssential_iff_inter_eq_singleton_zero`,
  `Papers.arxiv_2204_03220.isEssentialIn_iff_inter_ne_singleton_zero`,
  `Papers.arxiv_2204_03220.isEssentialIn_iff_inter_eq_singleton_zero`,
  `Papers.arxiv_2204_03220.isClosed_iff_not_exists_lt_isEssentialIn`,
  `Papers.arxiv_2204_03220.isEssentialIn_and_isEssential_of_isEssential`,
  `Papers.arxiv_2204_03220.isClosureOf_iff_isClosed_and_comap_isEssential`:
  `{0}`-intersection, proper-extension, flat-free forward transitivity, and induced-comodule
  characterizations.
* `Papers.arxiv_2204_03220.isEssential_iff_of_le`,
  `Papers.arxiv_2204_03220.isEssential_iff_isEssential_comap_subtype_of_le`,
  `Papers.arxiv_2204_03220.isEssentialIn_map_subtype_iff`,
  `Papers.arxiv_2204_03220.isEssential_map_subtype_iff`,
  `Papers.arxiv_2204_03220.exists_isClosureOf`,
  `Papers.arxiv_2204_03220.exists_isClosureOf_and_comap_isEssential`,
  `Papers.arxiv_2204_03220.exists_isClosed_complement_of_disjoint`,
  `Papers.arxiv_2204_03220.exists_isClosed_enlargements_of_disjoint`,
  `Papers.arxiv_2204_03220.not_forall_disjoint_exists_le_isEssential_sup`,
  `Papers.arxiv_2204_03220.exists_not_isEssentialIn_trans`:
  transitivity, closures, closed complements, repaired Tuganbaev enlargements, and non-flat /
  reversed-inclusion counterexamples.
* `Papers.arxiv_2204_03220.isQuasiContinuousComodule_iff_isCSComodule_and_hasCM3`,
  `Papers.arxiv_2204_03220.isCSComodule_of_isQuasiContinuousComodule`,
  `Papers.arxiv_2204_03220.hasCM1_iff_forall_exists_isCompl_and_comap_isEssential`,
  `Papers.arxiv_2204_03220.hasCM2_iff_forall_isCompl_equiv`,
  `Papers.arxiv_2204_03220.hasCM3_iff_forall_inter_eq_singleton_zero`,
  `Papers.arxiv_2204_03220.isContinuousComodule_iff_isCSComodule_and_hasCM2`,
  `Papers.arxiv_2204_03220.isCSComodule_of_isContinuousComodule`,
  `Papers.arxiv_2204_03220.hasCM2_of_isSummand`,
  `Papers.arxiv_2204_03220.hasCM3_of_isSummand`,
  `Papers.arxiv_2204_03220.isCSComodule_of_isCompl`,
  `Papers.arxiv_2204_03220.isQuasiContinuousComodule_of_isCompl`,
  `Papers.arxiv_2204_03220.isContinuousComodule_of_isCompl`,
  `Papers.arxiv_2204_03220.exists_isCompl_sup_of_isClosed_disjoint`,
  `Papers.arxiv_2204_03220.exists_closed_triple_projection_extends`,
  `Papers.arxiv_2204_03220.exists_isIdempotentElem_extension`,
  `Papers.arxiv_2204_03220.exists_isIdempotentElem_extension_of_isContinuousComodule`:
  `(CM₁)–(CM₃)` characterizations, summand inheritance, and idempotent extension.

## Source correspondence

* Definition 2 (`\label{essubcom}`, lines 290–293) — upstream predicates
  `TauCeti.Subcomodule.IsEssential`, `TauCeti.Subcomodule.IsEssentialIn`,
  `TauCeti.Subcomodule.IsClosed`, `TauCeti.Subcomodule.IsClosureOf`, and paper characterizations
  `Papers.arxiv_2204_03220.coe_eq_singleton_zero`,
  `Papers.arxiv_2204_03220.inter_coe_eq_singleton_zero_iff`,
  `Papers.arxiv_2204_03220.isEssential_iff_inter_ne_singleton_zero`,
  `Papers.arxiv_2204_03220.isEssential_iff_inter_eq_singleton_zero`,
  `Papers.arxiv_2204_03220.isEssentialIn_iff_inter_ne_singleton_zero`,
  `Papers.arxiv_2204_03220.isEssentialIn_iff_inter_eq_singleton_zero`,
  `Papers.arxiv_2204_03220.isClosed_iff_not_exists_lt_isEssentialIn`,
  `Papers.arxiv_2204_03220.isClosureOf_iff_isClosed_and_comap_isEssential`.
* Lemma 2 (`\label{lemmaessen}`, lines 297–304) —
  `Papers.arxiv_2204_03220.isEssentialIn_and_isEssential_of_isEssential` (forward direction
  without coalgebra flatness), `Papers.arxiv_2204_03220.isEssential_iff_of_le`,
  `Papers.arxiv_2204_03220.isEssential_iff_isEssential_comap_subtype_of_le`,
  `Papers.arxiv_2204_03220.isEssentialIn_map_subtype_iff`,
  `Papers.arxiv_2204_03220.isEssential_map_subtype_iff`, and non-flat transitivity
  counterexample `Papers.arxiv_2204_03220.exists_not_isEssentialIn_trans`.
* Lemma 3 (`\label{clossubcom}`, lines 307–346) —
  `Papers.arxiv_2204_03220.exists_isClosureOf`,
  `Papers.arxiv_2204_03220.exists_isClosureOf_and_comap_isEssential`,
  `Papers.arxiv_2204_03220.exists_isClosed_complement_of_disjoint`,
  `Papers.arxiv_2204_03220.exists_isClosed_enlargements_of_disjoint`,
  `Papers.arxiv_2204_03220.not_forall_disjoint_exists_le_isEssential_sup`.
* Conditions `(CM₁)–(CM₃)` & Definition 3 (`\label{contcom}`, lines 349–358) — upstream classes
  `TauCeti.Comodule.HasCM1`, `TauCeti.Comodule.HasCM2`, `TauCeti.Comodule.HasCM3`,
  `TauCeti.Comodule.IsCSComodule`, `TauCeti.Comodule.IsContinuousComodule`,
  `TauCeti.Comodule.IsQuasiContinuousComodule`, and paper theorems
  `Papers.arxiv_2204_03220.isQuasiContinuousComodule_iff_isCSComodule_and_hasCM3`,
  `Papers.arxiv_2204_03220.isCSComodule_of_isQuasiContinuousComodule`,
  `Papers.arxiv_2204_03220.hasCM1_iff_forall_exists_isCompl_and_comap_isEssential`,
  `Papers.arxiv_2204_03220.hasCM2_iff_forall_isCompl_equiv`,
  `Papers.arxiv_2204_03220.hasCM3_iff_forall_inter_eq_singleton_zero`,
  `Papers.arxiv_2204_03220.isContinuousComodule_iff_isCSComodule_and_hasCM2`,
  `Papers.arxiv_2204_03220.isCSComodule_of_isContinuousComodule`,
  `Papers.arxiv_2204_03220.hasCM2_of_isSummand`,
  `Papers.arxiv_2204_03220.hasCM3_of_isSummand`,
  `Papers.arxiv_2204_03220.isCSComodule_of_isCompl`,
  `Papers.arxiv_2204_03220.isQuasiContinuousComodule_of_isCompl`,
  `Papers.arxiv_2204_03220.isContinuousComodule_of_isCompl`.
* Lemma 4 (`\label{idemcom}`, lines 361–415) —
  `Papers.arxiv_2204_03220.exists_isCompl_sup_of_isClosed_disjoint`,
  `Papers.arxiv_2204_03220.exists_closed_triple_projection_extends`,
  `Papers.arxiv_2204_03220.exists_isIdempotentElem_extension`,
  `Papers.arxiv_2204_03220.exists_isIdempotentElem_extension_of_isContinuousComodule`.

## Statement notes

* In `\label{clossubcom}`(3) (line 311, and line 341 of its proof) of `arXiv:2204.03220v1`, the
  inclusions are printed in reversed direction as `M₁ ⊆ N₁, M₂ ⊆ N₂` with `M₁, M₂` unquantified and
  without `N₁ ∩ N₂ = 0`. As shown by lines 339–344, line 369, and Remark 19.4(3) of Tuganbaev
  (2002), the intended statement assumes `Disjoint N₁ N₂` and yields closed `M₁, M₂` with
  `N₁ ≤ M₁`, `N₂ ≤ M₂`, `Disjoint M₁ M₂`, `(M₁ ⊔ M₂).IsEssential`, and `∀ K, M₂ < K → M₁ ⊓ K ≠ ⊥`
  (`Papers.arxiv_2204_03220.exists_isClosed_enlargements_of_disjoint`); the literal
  `M₁ ≤ N₁, M₂ ≤ N₂` direction is refuted on `⨁ _ : Fin 3, ℤ` by
  `Papers.arxiv_2204_03220.not_forall_disjoint_exists_le_isEssential_sup`.
* The standing flatness hypothesis `[Module.Flat R C]` from Sections 2 and 4 is made explicit
  where induced subcomodule coactions and binary subcomodule meets are formed. In particular,
  `Papers.arxiv_2204_03220.exists_isClosureOf` and
  `Papers.arxiv_2204_03220.exists_isClosureOf_and_comap_isEssential` (for `\label{clossubcom}`(1),
  line 309) keep `[Module.Flat R C]`: without coalgebra flatness, binary intersections of
  subcomodules need not be subcomodules (`isEssentialIn_sSup_of_directedOn` cannot form `L ⊓ H`
  in `Subcomodule`), and both relative-essentiality transitivity (`\label{lemmaessen}`
  $(\Leftarrow)$) and the Zorn-maximality step on line 320 (`H` maximal with `N.IsEssentialIn H`
  is closed) fail, as witnessed on `ℤ × ZMod 2 × ZMod 2` and `(ZMod 2 × ZMod 2) × ZMod 8` by
  `Papers.arxiv_2204_03220.exists_not_isEssentialIn_trans`.
-/

public section

namespace Papers.arxiv_2204_03220

open TauCeti
open scoped DirectSum TensorProduct

universe u v w

section SetZeroSemiring
variable {R : Type u} {C : Type v} {M : Type w} [CommSemiring R]
  [AddCommMonoid C] [Module R C] [Coalgebra R C] [AddCommMonoid M] [Module R M] [Comodule R C M]

/-- A subcomodule has carrier `{0}` iff it equals `⊥`. -/
theorem coe_eq_singleton_zero {L : Subcomodule R C M} :
    (L : Set M) = {(0 : M)} ↔ L = ⊥ :=
  ⟨fun h ↦ Subcomodule.ext fun m ↦ by
      rw [← SetLike.mem_coe, h, Set.mem_singleton_iff, Subcomodule.mem_bot],
    fun h ↦ by subst h; ext m; simp⟩

/-- `(L : Set M) ∩ (N : Set M) = {(0 : M)}` iff `L.toSubmodule ⊓ N.toSubmodule = ⊥`. -/
theorem inter_coe_eq_singleton_zero_iff {L N : Subcomodule R C M} :
    (L : Set M) ∩ (N : Set M) = {(0 : M)} ↔ L.toSubmodule ⊓ N.toSubmodule = ⊥ := by
  refine ⟨fun h ↦ (Submodule.eq_bot_iff _).mpr fun m hm ↦ ?_, fun h ↦ Set.ext fun m ↦ ?_⟩
  · have hmem : m ∈ (L : Set M) ∩ (N : Set M) := ⟨hm.1, hm.2⟩
    rwa [h, Set.mem_singleton_iff] at hmem
  · rw [Set.mem_inter_iff, SetLike.mem_coe, SetLike.mem_coe, Set.mem_singleton_iff]
    exact ⟨fun hm ↦ (Submodule.mem_bot (R := R)).mp
        (h ▸ (show m ∈ L.toSubmodule ⊓ N.toSubmodule from hm)),
      fun hm ↦ hm ▸ ⟨zero_mem L, zero_mem N⟩⟩

/-- Set-intersection characterization of `Subcomodule.IsEssential` via `(L : Set M) ≠ {0}`. -/
theorem isEssential_iff_inter_ne_singleton_zero {N : Subcomodule R C M} :
    N.IsEssential ↔ ∀ L : Subcomodule R C M, (L : Set M) ≠ {(0 : M)} →
      (L : Set M) ∩ (N : Set M) ≠ {(0 : M)} :=
  Subcomodule.isEssential_iff.trans <| forall_congr' fun L ↦ by
    simp only [ne_eq, ← coe_eq_singleton_zero, ← inter_coe_eq_singleton_zero_iff]

/-- Contrapositive `{0}`-intersection characterization
`(L : Set M) ∩ (N : Set M) = {0} → L = {0}`. -/
theorem isEssential_iff_inter_eq_singleton_zero {N : Subcomodule R C M} :
    N.IsEssential ↔ ∀ L : Subcomodule R C M, (L : Set M) ∩ (N : Set M) = {(0 : M)} →
      (L : Set M) = {(0 : M)} :=
  Subcomodule.isEssential_iff_eq_bot.trans <| forall_congr' fun L ↦ by
    rw [inter_coe_eq_singleton_zero_iff, coe_eq_singleton_zero]

/-- Set-intersection characterization of relative essentiality `K.IsEssentialIn N`. -/
theorem isEssentialIn_iff_inter_ne_singleton_zero {K N : Subcomodule R C M} :
    K.IsEssentialIn N ↔ K ≤ N ∧ ∀ L : Subcomodule R C M, L ≤ N → (L : Set M) ≠ {(0 : M)} →
      (L : Set M) ∩ (K : Set M) ≠ {(0 : M)} :=
  Subcomodule.isEssentialIn_iff.trans <| and_congr_right fun _ ↦ forall_congr' fun L ↦
    imp_congr_right fun _ ↦ by
      simp only [ne_eq, ← coe_eq_singleton_zero, ← inter_coe_eq_singleton_zero_iff]

/-- Contrapositive `{0}`-intersection characterization of `K.IsEssentialIn N`. -/
theorem isEssentialIn_iff_inter_eq_singleton_zero {K N : Subcomodule R C M} :
    K.IsEssentialIn N ↔ K ≤ N ∧ ∀ L : Subcomodule R C M, L ≤ N →
      (L : Set M) ∩ (K : Set M) = {(0 : M)} → (L : Set M) = {(0 : M)} :=
  Subcomodule.isEssentialIn_iff_eq_bot.trans <| and_congr_right fun _ ↦ forall_congr' fun L ↦
    imp_congr_right fun _ ↦ by rw [inter_coe_eq_singleton_zero_iff, coe_eq_singleton_zero]

/-- `N` is closed in `M` iff it admits no proper relative essential extension `N < N'` in `M`. -/
theorem isClosed_iff_not_exists_lt_isEssentialIn {N : Subcomodule R C M} :
    N.IsClosed ↔ ¬ ∃ N' : Subcomodule R C M, N < N' ∧ N.IsEssentialIn N' :=
  Subcomodule.isClosed_iff.trans ⟨fun h ⟨N', hlt, hess⟩ ↦ hlt.ne (h N' hess),
    fun h N' hess ↦ eq_of_le_of_not_lt hess.1 fun hlt ↦ h ⟨N', hlt, hess⟩⟩

/-- Forward transitivity of essential subcomodules without coalgebra flatness: if `K ≤ N` and
`K` is essential in `M`, then `K` is relatively essential in `N` and `N` is essential in `M`. -/
theorem isEssentialIn_and_isEssential_of_isEssential {K N : Subcomodule R C M}
    (hKN : K ≤ N) (hK : K.IsEssential) : K.IsEssentialIn N ∧ N.IsEssential :=
  ⟨Subcomodule.isEssentialIn_iff.mpr ⟨hKN, fun L _ hL ↦ Subcomodule.isEssential_iff.mp hK L hL⟩,
    hK.mono hKN⟩

end SetZeroSemiring

section FlatEssentialAndClosures
variable {R : Type u} {C : Type v} {M : Type w} [CommRing R]
  [AddCommMonoid C] [Module R C] [Coalgebra R C] [Module.Flat R C]
  [AddCommGroup M] [Module R M] [Comodule R C M]

/-- Over a flat coalgebra, `N'` is a closure of `N` in `M` iff `N ≤ N'`, `N'.IsClosed`, and
`(N.comap N'.subtype).IsEssential`. -/
theorem isClosureOf_iff_isClosed_and_comap_isEssential {N' N : Subcomodule R C M} :
    N'.IsClosureOf N ↔ N ≤ N' ∧ N'.IsClosed ∧ (N.comap N'.subtype).IsEssential :=
  Subcomodule.isClosureOf_iff.trans
    ⟨fun ⟨hCl, hEss⟩ ↦
        ⟨hEss.1, hCl, (Subcomodule.isEssentialIn_iff_comap_subtype hEss.1).mp hEss⟩,
      fun ⟨hle, hCl, hEss⟩ ↦
        ⟨hCl, (Subcomodule.isEssentialIn_iff_comap_subtype hle).mpr hEss⟩⟩

/-- **Transitivity of essential subcomodules** (`IsEssentialIn` form): over a flat coalgebra `C`,
for `K, N : Subcomodule R C M` with `K ≤ N`, `K.IsEssential ↔ K.IsEssentialIn N ∧ N.IsEssential`.
-/
theorem isEssential_iff_of_le {K N : Subcomodule R C M} (hKN : K ≤ N) :
    K.IsEssential ↔ K.IsEssentialIn N ∧ N.IsEssential := by
  rw [Subcomodule.isEssential_iff_inf_eq_bot, Subcomodule.isEssentialIn_iff_inf_eq_bot,
    Subcomodule.isEssential_iff_inf_eq_bot]
  refine ⟨fun hK ↦ ⟨⟨hKN, fun H' _ hH'K ↦ hK H' hH'K⟩,
      fun H hHN ↦ hK H (le_bot_iff.mp (hHN ▸ inf_le_inf_left H hKN))⟩,
    fun ⟨⟨_, hKN_ess⟩, hN⟩ L hLK ↦ hN L (hKN_ess (L ⊓ N) inf_le_right ?_)⟩
  rwa [inf_assoc, inf_of_le_right hKN]

/-- **Transitivity of essential subcomodules** (intrinsic induced-comodule form) for `K ≤ N`. -/
theorem isEssential_iff_isEssential_comap_subtype_of_le {K N : Subcomodule R C M} (hKN : K ≤ N) :
    K.IsEssential ↔ (K.comap N.subtype).IsEssential ∧ N.IsEssential := by
  rw [isEssential_iff_of_le hKN, Subcomodule.isEssentialIn_iff_comap_subtype hKN]

/-- Relative essentiality of `K'.map N.subtype` in `N` coincides with essentiality of `K'` in
`N`. -/
theorem isEssentialIn_map_subtype_iff (N : Subcomodule R C M) (K' : Subcomodule R C N) :
    (K'.map N.subtype).IsEssentialIn N ↔ K'.IsEssential := by
  rw [Subcomodule.isEssentialIn_iff_comap_subtype (Subcomodule.map_subtype_le N K'),
    Subcomodule.comap_map_subtype]

/-- Essentiality of `K'.map N.subtype` in `M` holds iff `K'` is essential in `N` and `N` in
`M`. -/
theorem isEssential_map_subtype_iff (N : Subcomodule R C M) (K' : Subcomodule R C N) :
    (K'.map N.subtype).IsEssential ↔ K'.IsEssential ∧ N.IsEssential := by
  rw [isEssential_iff_of_le (Subcomodule.map_subtype_le N K'), isEssentialIn_map_subtype_iff]

/-- Every subcomodule `N` of `M` over a flat coalgebra admits at least one closure `H` in `M`. -/
theorem exists_isClosureOf (N : Subcomodule R C M) : ∃ H : Subcomodule R C M, H.IsClosureOf N :=
  Subcomodule.exists_isClosureOf N

/-- Every subcomodule `N` of `M` over a flat coalgebra admits at least one closure `H` in `M`,
together with `N ≤ H`, `H.IsClosed`, and `(N.comap H.subtype).IsEssential`. -/
theorem exists_isClosureOf_and_comap_isEssential (N : Subcomodule R C M) :
    ∃ H : Subcomodule R C M, H.IsClosureOf N ∧ N ≤ H ∧ H.IsClosed ∧
      (N.comap H.subtype).IsEssential :=
  let ⟨H, hH⟩ := Subcomodule.exists_isClosureOf N
  let ⟨hle, hCl, hEss⟩ := isClosureOf_iff_isClosed_and_comap_isEssential.mp hH
  ⟨H, hH, hle, hCl, hEss⟩

/-- **Existence of closed relative complements**: over a flat coalgebra, if `Disjoint G N`, then `G`
has a closed complement `H` containing `N` with `Disjoint G H`, `(G ⊔ H).IsEssential`, and
`∀ K, H < K → G ⊓ K ≠ ⊥`. -/
theorem exists_isClosed_complement_of_disjoint {G N : Subcomodule R C M} (hGN : Disjoint G N) :
    ∃ H : Subcomodule R C M, H.IsClosed ∧ N ≤ H ∧ Disjoint G H ∧ (G ⊔ H).IsEssential ∧
      ∀ K : Subcomodule R C M, H < K → G ⊓ K ≠ ⊥ :=
  let ⟨H, hNH, hGH, hCl, hEss, hMax⟩ :=
    Subcomodule.exists_isClosed_disjoint_and_isEssential_sup hGN
  ⟨H, hCl, hNH, hGH, hEss, hMax⟩

/-- **Repaired Tuganbaev closed-pair theorem**: for `Disjoint N₁ N₂` over a flat coalgebra, there
exist closed `M₁, M₂ : Subcomodule R C M` with `N₁ ≤ M₁`, `N₂ ≤ M₂`, `Disjoint M₁ M₂`,
`(M₁ ⊔ M₂).IsEssential`, and `∀ K, M₂ < K → M₁ ⊓ K ≠ ⊥`. -/
theorem exists_isClosed_enlargements_of_disjoint {N₁ N₂ : Subcomodule R C M} (hN : Disjoint N₁ N₂) :
    ∃ M₁ M₂ : Subcomodule R C M, M₁.IsClosed ∧ M₂.IsClosed ∧ N₁ ≤ M₁ ∧ N₂ ≤ M₂ ∧
      Disjoint M₁ M₂ ∧ (M₁ ⊔ M₂).IsEssential ∧ ∀ K : Subcomodule R C M, M₂ < K → M₁ ⊓ K ≠ ⊥ := by
  obtain ⟨M₂, hM₂Cl, hN₂M₂, hDisj₁₂, hEss₁₂, hMax₂⟩ := exists_isClosed_complement_of_disjoint hN
  obtain ⟨M₁, hM₁Cl, hN₁M₁Ess⟩ := Subcomodule.exists_isClosureOf N₁
  have hDisj : Disjoint M₁ M₂ := disjoint_iff.mpr <|
    (Subcomodule.isEssentialIn_iff_inf_eq_bot.mp hN₁M₁Ess).2 (M₁ ⊓ M₂) inf_le_left <| by
      rw [inf_assoc, inf_comm M₂ N₁, ← inf_assoc, inf_of_le_right hN₁M₁Ess.1,
        disjoint_iff.mp hDisj₁₂]
  exact ⟨M₁, M₂, hM₁Cl, hM₂Cl, hN₁M₁Ess.1, hN₂M₂, hDisj,
    ((isEssential_iff_of_le (sup_le_sup_right hN₁M₁Ess.1 M₂)).mp hEss₁₂).2,
    fun K hM₂K hM₁K ↦ hMax₂ K hM₂K (le_bot_iff.mp (hM₁K ▸ inf_le_inf_right K hN₁M₁Ess.1))⟩

end FlatEssentialAndClosures

/-- **Counterexample to reversed inclusions `M₁ ≤ N₁, M₂ ≤ N₂`**: in `⨁ _ : Fin 3, ℤ` over the flat
`ℤ`-coalgebra `ℤ`, the first two coordinate summands `N₁, N₂` are nonzero and disjoint, yet no
subcomodules `M₁ ≤ N₁` and `M₂ ≤ N₂` make `M₁ ⊔ M₂` essential. -/
theorem not_forall_disjoint_exists_le_isEssential_sup :
    ∃ N₁ N₂ : Subcomodule ℤ ℤ (⨁ _ : Fin 3, ℤ), N₁ ≠ ⊥ ∧ N₂ ≠ ⊥ ∧ Disjoint N₁ N₂ ∧
      ∀ M₁ M₂ : Subcomodule ℤ ℤ (⨁ _ : Fin 3, ℤ), M₁ ≤ N₁ → M₂ ≤ N₂ → ¬ (M₁ ⊔ M₂).IsEssential := by
  let fam : Fin 3 → Type := fun _ ↦ ℤ
  have comp_zero {i j : Fin 3} (hij : i ≠ j) {x : ⨁ _ : Fin 3, ℤ}
      (hx : x ∈ (DirectSum.lofComodHom ℤ ℤ fam i).range) :
      DirectSum.component ℤ (Fin 3) fam j x = 0 := by
    obtain ⟨a, rfl⟩ := Comodule.Hom.mem_range.mp hx; simp [DirectSum.component.of, hij]
  have hN_ne (i : Fin 3) : (DirectSum.lofComodHom ℤ ℤ fam i).range ≠ ⊥ := by
    refine Subcomodule.ne_bot_iff.mpr ⟨DirectSum.lofComodHom ℤ ℤ fam i (1 : ℤ),
      Comodule.Hom.mem_range_self _ 1, fun h0 ↦ one_ne_zero (α := ℤ) ?_⟩
    simpa [DirectSum.component.of] using congrArg (DirectSum.component ℤ (Fin 3) fam i) h0
  refine ⟨(DirectSum.lofComodHom ℤ ℤ fam 0).range, (DirectSum.lofComodHom ℤ ℤ fam 1).range,
    hN_ne 0, hN_ne 1, disjoint_iff.mpr (eq_bot_iff.mpr fun x hx ↦ ?_),
    fun M₁ M₂ hM₁ hM₂ hEss ↦ hN_ne 2 ?_⟩
  · obtain ⟨hx₁, hx₂⟩ := Subcomodule.mem_inf.mp hx
    refine Subcomodule.mem_bot.mpr (DirectSum.ext_component ℤ fun j ↦ ?_)
    rw [map_zero]; fin_cases j
    exacts [comp_zero (by decide) hx₂, comp_zero (by decide) hx₁, comp_zero (by decide) hx₁]
  · refine (Subcomodule.isEssential_iff_inf_eq_bot.mp hEss)
      (DirectSum.lofComodHom ℤ ℤ fam 2).range (eq_bot_iff.mpr fun x hx ↦ ?_)
    obtain ⟨hx₃, hx₁₂⟩ := Subcomodule.mem_inf.mp hx
    obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Subcomodule.mem_sup.mp hx₁₂
    refine Subcomodule.mem_bot.mpr (DirectSum.ext_component ℤ fun j ↦ ?_)
    rw [map_zero]; fin_cases j
    exacts [comp_zero (by decide) hx₃, comp_zero (by decide) hx₃,
      by rw [map_add, comp_zero (by decide) (hM₁ hy₁), comp_zero (by decide) (hM₂ hy₂), add_zero]]

section NonFlatTransitivityCounterexample

private abbrev NonFlatC := ℤ × ZMod 2 × ZMod 2
private abbrev NonFlatM := (ZMod 2 × ZMod 2) × ZMod 8

private def nfE0 : NonFlatC := (1, 0, 0)
private def nfD0 : NonFlatC := (0, 1, 0)
private def nfD1 : NonFlatC := (0, 0, 1)

private theorem zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem zmod8_cases (c : ZMod 8) :
    c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 := by
  fin_cases c <;> first
  | exact Or.inl rfl
  | exact Or.inr (Or.inl rfl)
  | exact Or.inr (Or.inr (Or.inl rfl))
  | exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))

private theorem zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  rcases zmod2_cases a with rfl | rfl
  · rfl
  · decide

private def nfZLinear {A B : Type*} [AddCommGroup A] [Module ℤ A] [AddCommGroup B] [Module ℤ B]
    (f : A →+ B) : A →ₗ[ℤ] B where
  toFun := f
  map_add' := f.map_add
  map_smul' r a := by
    simpa only [RingHom.id_apply, Int.cast_id] using map_intCast_smul f ℤ ℤ r a

private def nfCLinear {P : Type*} [AddCommGroup P] [Module ℤ P] (p₀ p₁ p₂ : P)
    (h₁ : p₁ + p₁ = 0) (h₂ : p₂ + p₂ = 0) : NonFlatC →ₗ[ℤ] P :=
  nfZLinear
    { toFun := fun c ↦ c.1 • p₀ + (if c.2.1 = 0 then 0 else p₁) + (if c.2.2 = 0 then 0 else p₂)
      map_zero' := by simp
      map_add' := fun ⟨n₁, u₁, v₁⟩ ⟨n₂, u₂, v₂⟩ ↦ by
        simp only [Prod.mk_add_mk]
        rw [add_zsmul]
        have h11 : (1 : ZMod 2) + 1 = 0 := by decide
        have hu : (if u₁ + u₂ = 0 then (0 : P) else p₁) =
            (if u₁ = 0 then 0 else p₁) + (if u₂ = 0 then 0 else p₁) := by
          rcases zmod2_cases u₁ with rfl | rfl <;> rcases zmod2_cases u₂ with rfl | rfl
          · simp
          · simp
          · simp
          · rw [h11]; simp [h₁]
        have hv : (if v₁ + v₂ = 0 then (0 : P) else p₂) =
            (if v₁ = 0 then 0 else p₂) + (if v₂ = 0 then 0 else p₂) := by
          rcases zmod2_cases v₁ with rfl | rfl <;> rcases zmod2_cases v₂ with rfl | rfl
          · simp
          · simp
          · simp
          · rw [h11]; simp [h₂]
        rw [hu, hv]; abel }

private theorem nfC_ext {P : Type*} [AddCommGroup P] [Module ℤ P] {f g : NonFlatC →ₗ[ℤ] P}
    (h0 : f nfE0 = g nfE0) (h1 : f nfD0 = g nfD0) (h2 : f nfD1 = g nfD1) : f = g := by
  refine LinearMap.ext fun ⟨n, u, v⟩ ↦ ?_
  have hc : (n, u, v) =
      n • nfE0 + (if u = 0 then 0 else nfD0) + (if v = 0 then 0 else nfD1) := by
    rcases zmod2_cases u with rfl | rfl <;> rcases zmod2_cases v with rfl | rfl <;>
      ext <;> simp [nfE0, nfD0, nfD1]
  rw [hc, map_add, map_add, map_add, map_add, f.map_smul, g.map_smul, h0]
  rcases zmod2_cases u with rfl | rfl <;> rcases zmod2_cases v with rfl | rfl
  · simp
  · simp [h2]
  · simp [h1]
  · simp [h1, h2]

private noncomputable def nfDeltaD0 : NonFlatC ⊗[ℤ] NonFlatC :=
  nfD0 ⊗ₜ[ℤ] nfE0 + nfE0 ⊗ₜ[ℤ] nfD0 + nfD0 ⊗ₜ[ℤ] nfD0 + nfD1 ⊗ₜ[ℤ] nfD1

private noncomputable def nfDeltaD1 : NonFlatC ⊗[ℤ] NonFlatC :=
  nfE0 ⊗ₜ[ℤ] nfD1 + nfD1 ⊗ₜ[ℤ] nfE0 + nfD0 ⊗ₜ[ℤ] nfD1 + nfD1 ⊗ₜ[ℤ] nfD0 + nfD1 ⊗ₜ[ℤ] nfD1

private theorem nfD0_tmul_self_add (x : NonFlatC) :
    nfD0 ⊗ₜ[ℤ] x + nfD0 ⊗ₜ[ℤ] x = 0 := by
  rw [← TensorProduct.add_tmul, show nfD0 + nfD0 = 0 from by
    ext <;> simp [nfD0, zmod2_add_self], TensorProduct.zero_tmul]

private theorem tmul_nfD0_self_add (x : NonFlatC) :
    x ⊗ₜ[ℤ] nfD0 + x ⊗ₜ[ℤ] nfD0 = 0 := by
  rw [← TensorProduct.tmul_add, show nfD0 + nfD0 = 0 from by
    ext <;> simp [nfD0, zmod2_add_self], TensorProduct.tmul_zero]

private theorem nfD1_tmul_self_add (x : NonFlatC) :
    nfD1 ⊗ₜ[ℤ] x + nfD1 ⊗ₜ[ℤ] x = 0 := by
  rw [← TensorProduct.add_tmul, show nfD1 + nfD1 = 0 from by
    ext <;> simp [nfD1, zmod2_add_self], TensorProduct.zero_tmul]

private theorem tmul_nfD1_self_add (x : NonFlatC) :
    x ⊗ₜ[ℤ] nfD1 + x ⊗ₜ[ℤ] nfD1 = 0 := by
  rw [← TensorProduct.tmul_add, show nfD1 + nfD1 = 0 from by
    ext <;> simp [nfD1, zmod2_add_self], TensorProduct.tmul_zero]

private theorem nfDeltaD0_add_self : nfDeltaD0 + nfDeltaD0 = 0 := by
  simp only [nfDeltaD0]
  have h1 : nfD0 ⊗ₜ[ℤ] nfE0 + nfD0 ⊗ₜ[ℤ] nfE0 = 0 := nfD0_tmul_self_add nfE0
  have h2 : nfE0 ⊗ₜ[ℤ] nfD0 + nfE0 ⊗ₜ[ℤ] nfD0 = 0 := tmul_nfD0_self_add nfE0
  have h3 : nfD0 ⊗ₜ[ℤ] nfD0 + nfD0 ⊗ₜ[ℤ] nfD0 = 0 := nfD0_tmul_self_add nfD0
  have h4 : nfD1 ⊗ₜ[ℤ] nfD1 + nfD1 ⊗ₜ[ℤ] nfD1 = 0 := nfD1_tmul_self_add nfD1
  calc _ = (nfD0 ⊗ₜ[ℤ] nfE0 + nfD0 ⊗ₜ[ℤ] nfE0) + (nfE0 ⊗ₜ[ℤ] nfD0 + nfE0 ⊗ₜ[ℤ] nfD0) +
        (nfD0 ⊗ₜ[ℤ] nfD0 + nfD0 ⊗ₜ[ℤ] nfD0) + (nfD1 ⊗ₜ[ℤ] nfD1 + nfD1 ⊗ₜ[ℤ] nfD1) := by abel
    _ = 0 := by rw [h1, h2, h3, h4, add_zero, add_zero, add_zero]

private theorem nfDeltaD1_add_self : nfDeltaD1 + nfDeltaD1 = 0 := by
  simp only [nfDeltaD1]
  have h1 : nfE0 ⊗ₜ[ℤ] nfD1 + nfE0 ⊗ₜ[ℤ] nfD1 = 0 := tmul_nfD1_self_add nfE0
  have h2 : nfD1 ⊗ₜ[ℤ] nfE0 + nfD1 ⊗ₜ[ℤ] nfE0 = 0 := nfD1_tmul_self_add nfE0
  have h3 : nfD0 ⊗ₜ[ℤ] nfD1 + nfD0 ⊗ₜ[ℤ] nfD1 = 0 := nfD0_tmul_self_add nfD1
  have h4 : nfD1 ⊗ₜ[ℤ] nfD0 + nfD1 ⊗ₜ[ℤ] nfD0 = 0 := nfD1_tmul_self_add nfD0
  have h5 : nfD1 ⊗ₜ[ℤ] nfD1 + nfD1 ⊗ₜ[ℤ] nfD1 = 0 := nfD1_tmul_self_add nfD1
  calc _ = (nfE0 ⊗ₜ[ℤ] nfD1 + nfE0 ⊗ₜ[ℤ] nfD1) + (nfD1 ⊗ₜ[ℤ] nfE0 + nfD1 ⊗ₜ[ℤ] nfE0) +
        (nfD0 ⊗ₜ[ℤ] nfD1 + nfD0 ⊗ₜ[ℤ] nfD1) + (nfD1 ⊗ₜ[ℤ] nfD0 + nfD1 ⊗ₜ[ℤ] nfD0) +
        (nfD1 ⊗ₜ[ℤ] nfD1 + nfD1 ⊗ₜ[ℤ] nfD1) := by abel
    _ = 0 := by rw [h1, h2, h3, h4, h5, add_zero, add_zero, add_zero, add_zero]

private noncomputable def nfComul :
    @LinearMap ℤ ℤ Int.instCommSemiring.toSemiring Int.instCommSemiring.toSemiring
      (RingHom.id ℤ) NonFlatC (NonFlatC ⊗[ℤ] NonFlatC) _ _
      (AddCommGroup.toIntModule NonFlatC) TensorProduct.instModule :=
  nfCLinear (nfE0 ⊗ₜ[ℤ] nfE0) nfDeltaD0 nfDeltaD1 nfDeltaD0_add_self nfDeltaD1_add_self

private theorem nfComul_e0 : nfComul nfE0 = nfE0 ⊗ₜ[ℤ] nfE0 := by
  simp [nfComul, nfCLinear, nfZLinear, nfE0]

private theorem nfComul_d0 : nfComul nfD0 = nfDeltaD0 := by
  simp [nfComul, nfCLinear, nfZLinear, nfD0]

private theorem nfComul_d1 : nfComul nfD1 = nfDeltaD1 := by
  simp [nfComul, nfCLinear, nfZLinear, nfD1]

@[instance_reducible]
private noncomputable def nfCoalgebra : Coalgebra ℤ NonFlatC where
  comul := nfComul
  counit := LinearMap.fst ℤ ℤ (ZMod 2 × ZMod 2)
  coassoc := by
    refine nfC_ext ?_ ?_ ?_
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, nfComul_e0,
        LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.assoc_tmul]
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, nfComul_d0, nfDeltaD0, map_add,
        LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, nfComul_e0, nfComul_d1, nfDeltaD1,
        TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.assoc_tmul]
      abel
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, nfComul_d1, nfDeltaD1, map_add,
        LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, nfComul_e0, nfComul_d0, nfDeltaD0,
        TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.assoc_tmul]
      abel
  rTensor_counit_comp_comul := by
    refine nfC_ext ?_ ?_ ?_
    · simp only [LinearMap.comp_apply, nfComul_e0, LinearMap.rTensor_tmul]; rfl
    · simp only [LinearMap.comp_apply, nfComul_d0, nfDeltaD0, map_add, LinearMap.rTensor_tmul]
      change (0 : ℤ) ⊗ₜ nfE0 + (1 : ℤ) ⊗ₜ nfD0 + (0 : ℤ) ⊗ₜ nfD0 + (0 : ℤ) ⊗ₜ nfD1 =
        (1 : ℤ) ⊗ₜ nfD0
      simp
    · simp only [LinearMap.comp_apply, nfComul_d1, nfDeltaD1, map_add, LinearMap.rTensor_tmul]
      change (1 : ℤ) ⊗ₜ nfD1 + (0 : ℤ) ⊗ₜ nfE0 + (0 : ℤ) ⊗ₜ nfD1 + (0 : ℤ) ⊗ₜ nfD0 +
        (0 : ℤ) ⊗ₜ nfD1 = (1 : ℤ) ⊗ₜ nfD1
      simp
  lTensor_counit_comp_comul := by
    refine nfC_ext ?_ ?_ ?_
    · simp only [LinearMap.comp_apply, nfComul_e0, LinearMap.lTensor_tmul]; rfl
    · simp only [LinearMap.comp_apply, nfComul_d0, nfDeltaD0, map_add, LinearMap.lTensor_tmul]
      change nfD0 ⊗ₜ[ℤ] (1 : ℤ) + nfE0 ⊗ₜ[ℤ] (0 : ℤ) + nfD0 ⊗ₜ[ℤ] (0 : ℤ) +
        nfD1 ⊗ₜ[ℤ] (0 : ℤ) = nfD0 ⊗ₜ[ℤ] (1 : ℤ)
      simp
    · simp only [LinearMap.comp_apply, nfComul_d1, nfDeltaD1, map_add, LinearMap.lTensor_tmul]
      change nfE0 ⊗ₜ[ℤ] (0 : ℤ) + nfD1 ⊗ₜ[ℤ] (1 : ℤ) + nfD0 ⊗ₜ[ℤ] (0 : ℤ) +
        nfD1 ⊗ₜ[ℤ] (0 : ℤ) + nfD1 ⊗ₜ[ℤ] (0 : ℤ) = nfD1 ⊗ₜ[ℤ] (1 : ℤ)
      simp

attribute [local instance] nfCoalgebra

private def nfM10 : NonFlatM := ((1, 0), 0)
private def nfM01 : NonFlatM := ((0, 1), 0)
private def nfM001 : NonFlatM := ((0, 0), 1)

private theorem nfM_ext {P : Type*} [AddCommGroup P] [Module ℤ P] {f g : NonFlatM →ₗ[ℤ] P}
    (h1 : f nfM10 = g nfM10) (h2 : f nfM01 = g nfM01) (h3 : f nfM001 = g nfM001) : f = g := by
  refine LinearMap.ext fun ⟨⟨a, b⟩, c⟩ ↦ ?_
  have hc : ((0 : ZMod 2 × ZMod 2), c) = (c.val : ℤ) • nfM001 := by
    ext <;> simp [nfM001]
  have hm : ((a, b), c) =
      (if a = 0 then 0 else nfM10) + (if b = 0 then 0 else nfM01) + (c.val : ℤ) • nfM001 := by
    rw [← hc]
    rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
      ext <;> simp [nfM10, nfM01]
  rw [hm, map_add, map_add, map_add, map_add, f.map_smul, g.map_smul, h3]
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
  · simp
  · simp [h2]
  · simp [h1]
  · simp [h1, h2]

private def nfProj1 : NonFlatM →ₗ[ℤ] NonFlatM where
  toFun m := (m.1, 0)
  map_add' _ _ := rfl
  map_smul' _ _ := by ext <;> simp

private def nfDM : NonFlatM →ₗ[ℤ] NonFlatM where
  toFun m := ((m.1.2, m.1.1 + m.1.2), 0)
  map_add' _ _ := by (ext <;> simp); abel
  map_smul' _ _ := by ext <;> simp [smul_add]

private noncomputable def nfCoact :
    @LinearMap ℤ ℤ Int.instCommSemiring.toSemiring Int.instCommSemiring.toSemiring
      (RingHom.id ℤ) NonFlatM (NonFlatM ⊗[ℤ] NonFlatC) _ _
      (AddCommGroup.toIntModule NonFlatM) TensorProduct.instModule :=
  (TensorProduct.mk ℤ NonFlatM NonFlatC).flip nfE0 +
    ((TensorProduct.mk ℤ NonFlatM NonFlatC).flip nfD0).comp (nfZLinear nfProj1.toAddMonoidHom) +
    ((TensorProduct.mk ℤ NonFlatM NonFlatC).flip nfD1).comp (nfZLinear nfDM.toAddMonoidHom)

private theorem nfCoact_m10 :
    nfCoact nfM10 = nfM10 ⊗ₜ[ℤ] nfE0 + nfM10 ⊗ₜ[ℤ] nfD0 + nfM01 ⊗ₜ[ℤ] nfD1 := by
  have h1 : nfProj1 nfM10 = nfM10 := by ext <;> simp [nfProj1, nfM10]
  have h2 : nfDM nfM10 = nfM01 := by ext <;> simp [nfDM, nfM10, nfM01]
  change (TensorProduct.mk ℤ NonFlatM NonFlatC).flip nfE0 nfM10 +
      (TensorProduct.mk ℤ NonFlatM NonFlatC).flip nfD0 (nfProj1 nfM10) +
      (TensorProduct.mk ℤ NonFlatM NonFlatC).flip nfD1 (nfDM nfM10) = _
  rw [h1, h2]; rfl

private theorem nfCoact_m01 :
    nfCoact nfM01 =
      nfM01 ⊗ₜ[ℤ] nfE0 + nfM01 ⊗ₜ[ℤ] nfD0 + (nfM10 + nfM01) ⊗ₜ[ℤ] nfD1 := by
  have h1 : nfProj1 nfM01 = nfM01 := by ext <;> simp [nfProj1, nfM01]
  have h2 : nfDM nfM01 = nfM10 + nfM01 := by ext <;> simp [nfDM, nfM01, nfM10]
  change (TensorProduct.mk ℤ NonFlatM NonFlatC).flip nfE0 nfM01 +
      (TensorProduct.mk ℤ NonFlatM NonFlatC).flip nfD0 (nfProj1 nfM01) +
      (TensorProduct.mk ℤ NonFlatM NonFlatC).flip nfD1 (nfDM nfM01) = _
  rw [h1, h2]; rfl

private theorem nfCoact_m001 : nfCoact nfM001 = nfM001 ⊗ₜ[ℤ] nfE0 := by
  have h1 : nfProj1 nfM001 = 0 := by ext <;> simp [nfProj1, nfM001]
  have h2 : nfDM nfM001 = 0 := by ext <;> simp [nfDM, nfM001]
  change (TensorProduct.mk ℤ NonFlatM NonFlatC).flip nfE0 nfM001 +
      (TensorProduct.mk ℤ NonFlatM NonFlatC).flip nfD0 (nfProj1 nfM001) +
      (TensorProduct.mk ℤ NonFlatM NonFlatC).flip nfD1 (nfDM nfM001) = _
  rw [h1, h2, map_zero, map_zero, add_zero, add_zero]; rfl

@[instance_reducible]
private noncomputable def nfComodule : Comodule ℤ NonFlatC NonFlatM where
  coact := nfCoact
  coassoc := by
    refine nfM_ext ?_ ?_ ?_
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      change (TensorProduct.assoc ℤ NonFlatM NonFlatC NonFlatC)
          ((LinearMap.rTensor NonFlatC nfCoact) (nfCoact nfM10)) =
        (LinearMap.lTensor NonFlatM CoalgebraStruct.comul) (nfCoact nfM10)
      rw [nfCoact_m10]
      simp only [map_add, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul]
      rw [nfCoact_m10, nfCoact_m01]
      simp only [TensorProduct.add_tmul, map_add, TensorProduct.assoc_tmul]
      change _ = nfM10 ⊗ₜ[ℤ] nfComul nfE0 + nfM10 ⊗ₜ[ℤ] nfComul nfD0 +
        nfM01 ⊗ₜ[ℤ] nfComul nfD1
      rw [nfComul_e0, nfComul_d0, nfComul_d1]
      simp only [nfDeltaD0, nfDeltaD1, TensorProduct.tmul_add]
      ac_rfl
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      change (TensorProduct.assoc ℤ NonFlatM NonFlatC NonFlatC)
          ((LinearMap.rTensor NonFlatC nfCoact) (nfCoact nfM01)) =
        (LinearMap.lTensor NonFlatM CoalgebraStruct.comul) (nfCoact nfM01)
      rw [nfCoact_m01]
      simp only [map_add, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul]
      rw [nfCoact_m01, nfCoact_m10]
      simp only [TensorProduct.add_tmul, map_add, TensorProduct.assoc_tmul]
      change _ = nfM01 ⊗ₜ[ℤ] nfComul nfE0 + nfM01 ⊗ₜ[ℤ] nfComul nfD0 +
        (nfM10 ⊗ₜ[ℤ] nfComul nfD1 + nfM01 ⊗ₜ[ℤ] nfComul nfD1)
      rw [nfComul_e0, nfComul_d0, nfComul_d1]
      simp only [nfDeltaD0, nfDeltaD1, TensorProduct.tmul_add]
      ac_rfl
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      change (TensorProduct.assoc ℤ NonFlatM NonFlatC NonFlatC)
          ((LinearMap.rTensor NonFlatC nfCoact) (nfCoact nfM001)) =
        (LinearMap.lTensor NonFlatM CoalgebraStruct.comul) (nfCoact nfM001)
      rw [nfCoact_m001, LinearMap.rTensor_tmul, nfCoact_m001, TensorProduct.assoc_tmul,
        LinearMap.lTensor_tmul]
      change nfM001 ⊗ₜ[ℤ] (nfE0 ⊗ₜ[ℤ] nfE0) = nfM001 ⊗ₜ[ℤ] nfComul nfE0
      rw [nfComul_e0]
  lTensor_counit_comp_coact := by
    refine nfM_ext ?_ ?_ ?_
    · rw [LinearMap.comp_apply]
      change (LinearMap.lTensor NonFlatM CoalgebraStruct.counit) (nfCoact nfM10) =
        ((TensorProduct.mk ℤ NonFlatM ℤ).flip 1) nfM10
      rw [nfCoact_m10, map_add, map_add, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul,
        LinearMap.lTensor_tmul]
      change nfM10 ⊗ₜ[ℤ] (1 : ℤ) + nfM10 ⊗ₜ[ℤ] (0 : ℤ) + nfM01 ⊗ₜ[ℤ] (0 : ℤ) = nfM10 ⊗ₜ[ℤ] 1
      simp
    · rw [LinearMap.comp_apply]
      change (LinearMap.lTensor NonFlatM CoalgebraStruct.counit) (nfCoact nfM01) =
        ((TensorProduct.mk ℤ NonFlatM ℤ).flip 1) nfM01
      rw [nfCoact_m01, map_add, map_add, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul,
        LinearMap.lTensor_tmul]
      change nfM01 ⊗ₜ[ℤ] (1 : ℤ) + nfM01 ⊗ₜ[ℤ] (0 : ℤ) + (nfM10 + nfM01) ⊗ₜ[ℤ] (0 : ℤ) =
        nfM01 ⊗ₜ[ℤ] 1
      simp
    · rw [LinearMap.comp_apply]
      change (LinearMap.lTensor NonFlatM CoalgebraStruct.counit) (nfCoact nfM001) =
        ((TensorProduct.mk ℤ NonFlatM ℤ).flip 1) nfM001
      rw [nfCoact_m001, LinearMap.lTensor_tmul]
      rfl

attribute [local instance] nfComodule

private def nfFstProj : NonFlatM →ₗ[ℤ] ZMod 2 × ZMod 2 where
  toFun m := m.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def nfExtractD1Bilin : NonFlatM →ₗ[ℤ] NonFlatC →ₗ[ℤ] ZMod 2 × ZMod 2 where
  toFun m :=
    nfCLinear 0 0 m.1 (by simp) (by ext <;> simp [zmod2_add_self])
  map_add' m₁ m₂ := nfC_ext
    (by simp [nfCLinear, nfZLinear, nfE0])
    (by simp [nfCLinear, nfZLinear, nfD0])
    (by simp [nfCLinear, nfZLinear, nfD1])
  map_smul' r m := nfC_ext
    (by simp [nfCLinear, nfZLinear, nfE0])
    (by simp [nfCLinear, nfZLinear, nfD0])
    (by simp [nfCLinear, nfZLinear, nfD1])

private noncomputable def nfExtractD1 :=
  TensorProduct.lift nfExtractD1Bilin

private theorem nfExtractD1_tmul (m : NonFlatM) (c : NonFlatC) :
    nfExtractD1 (m ⊗ₜ[ℤ] c) = if c.2.2 = 0 then 0 else m.1 := by
  dsimp only [nfExtractD1]
  rw [TensorProduct.lift.tmul]
  simp only [nfExtractD1Bilin, LinearMap.coe_mk, AddHom.coe_mk, nfCLinear, nfZLinear,
    AddMonoidHom.coe_mk, smul_zero, zero_add, ite_self]
  change (if c.2.2 = 0 then 0 else m.1) = _
  rfl

private theorem nfExtractD1_coact (m : NonFlatM) :
    nfExtractD1 (Comodule.coact (R := ℤ) (C := NonFlatC) m) = (m.1.2, m.1.1 + m.1.2) := by
  change nfExtractD1 (m ⊗ₜ[ℤ] nfE0 + nfProj1 m ⊗ₜ[ℤ] nfD0 + nfDM m ⊗ₜ[ℤ] nfD1) = _
  simp only [map_add, nfExtractD1_tmul]
  have hE0 : nfE0.2.2 = 0 := rfl
  have hD0 : nfD0.2.2 = 0 := rfl
  have hD1 : nfD1.2.2 ≠ 0 := by simp [nfD1]
  simp only [hE0, hD0, ↓reduceIte, zero_add]
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hD1]
  rfl

private theorem nf_step (S : Subcomodule ℤ NonFlatC NonFlatM) {m : NonFlatM} (hm : m ∈ S) :
    ∃ c' : ZMod 8, ((m.1.2, m.1.1 + m.1.2), c') ∈ S := by
  obtain ⟨y, hy⟩ := S.coact_mem hm
  have hmap : ∀ z : S.carrier ⊗[ℤ] NonFlatC,
      nfExtractD1 (TensorProduct.map S.carrier.subtype LinearMap.id z) ∈
        S.toSubmodule.map nfFstProj := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul s c =>
      simp only [TensorProduct.map_tmul, Submodule.coe_subtype, LinearMap.id_apply,
        nfExtractD1_tmul]
      split_ifs
      · exact zero_mem _
      · exact ⟨s.1, s.2, rfl⟩
    | add x₁ x₂ ih₁ ih₂ =>
      rw [map_add, map_add]
      exact add_mem ih₁ ih₂
  have hmem := hmap y
  rw [hy, nfExtractD1_coact] at hmem
  obtain ⟨s, hs, hsp⟩ := Submodule.mem_map.mp hmem
  exact ⟨s.2, by rwa [show ((m.1.2, m.1.1 + m.1.2), s.2) = s from Prod.ext hsp.symm rfl]⟩

private theorem nf_tmul_mem_range_of_add_two_smul (S : Submodule ℤ NonFlatM)
    {x s : NonFlatM} (hs : s ∈ S) (m' : NonFlatM) (hx : x = s + (2 : ℤ) • m')
    {d : NonFlatC} (hd : d + d = 0) :
    x ⊗ₜ[ℤ] d ∈ LinearMap.range (S.subtype.rTensor NonFlatC) := by
  subst hx
  rw [TensorProduct.add_tmul, TensorProduct.smul_tmul, two_zsmul, hd,
    TensorProduct.tmul_zero, add_zero]
  exact ⟨⟨s, hs⟩ ⊗ₜ[ℤ] d, rfl⟩

private theorem nf_coact_mem_of (S : Submodule ℤ NonFlatM)
    (h1 : ∀ m ∈ S, ∃ s ∈ S, ∃ m' : NonFlatM, nfProj1 m = s + (2 : ℤ) • m')
    (h2 : ∀ m ∈ S, ∃ s ∈ S, ∃ m' : NonFlatM, nfDM m = s + (2 : ℤ) • m')
    {m : NonFlatM} (hm : m ∈ S) :
    Comodule.coact (R := ℤ) (C := NonFlatC) m ∈ LinearMap.range (S.subtype.rTensor NonFlatC) := by
  obtain ⟨s₁, hs₁, m₁, hm₁⟩ := h1 m hm
  obtain ⟨s₂, hs₂, m₂, hm₂⟩ := h2 m hm
  change m ⊗ₜ[ℤ] nfE0 + nfProj1 m ⊗ₜ[ℤ] nfD0 + nfDM m ⊗ₜ[ℤ] nfD1 ∈ _
  refine add_mem (add_mem ⟨⟨m, hm⟩ ⊗ₜ[ℤ] nfE0, rfl⟩ ?_) ?_
  · exact nf_tmul_mem_range_of_add_two_smul S hs₁ m₁ hm₁ (by decide)
  · exact nf_tmul_mem_range_of_add_two_smul S hs₂ m₂ hm₂ (by decide)

private def nfM004 : NonFlatM := ((0, 0), 4)
private def nfM102 : NonFlatM := ((1, 0), 2)
private def nfM002 : NonFlatM := ((0, 0), 2)

private def nfK_sub : Submodule ℤ NonFlatM := Submodule.span ℤ {nfM004}
private def nfL_sub : Submodule ℤ NonFlatM := Submodule.span ℤ {nfM01, nfM10}
private def nfN_sub : Submodule ℤ NonFlatM := Submodule.span ℤ {nfM01, nfM102}
private def nfP_sub : Submodule ℤ NonFlatM := Submodule.span ℤ {nfM01, nfM10, nfM002}

private theorem nfProj1_m01 : nfProj1 nfM01 = nfM01 := by ext <;> simp [nfProj1, nfM01]
private theorem nfProj1_m10 : nfProj1 nfM10 = nfM10 := by ext <;> simp [nfProj1, nfM10]
private theorem nfProj1_m002 : nfProj1 nfM002 = 0 := by ext <;> simp [nfProj1, nfM002]
private theorem nfDM_m01 : nfDM nfM01 = nfM10 + nfM01 := by
  ext <;> simp [nfDM, nfM01, nfM10]
private theorem nfDM_m10 : nfDM nfM10 = nfM01 := by ext <;> simp [nfDM, nfM01, nfM10]
private theorem nfDM_m002 : nfDM nfM002 = 0 := by ext <;> simp [nfDM, nfM002]

private noncomputable def nfK : Subcomodule ℤ NonFlatC NonFlatM :=
  Subcomodule.ofSubmodule nfK_sub (fun m hm ↦ by
    refine nf_coact_mem_of nfK_sub (fun x hx ↦ ⟨0, zero_mem _, 0, ?_⟩)
      (fun x hx ↦ ⟨0, zero_mem _, 0, ?_⟩) hm
    · obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx
      have hp : nfProj1 nfM004 = 0 := by ext <;> simp [nfProj1, nfM004]
      rw [map_smul, hp, smul_zero, zero_add, smul_zero]
    · obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx
      have hdm : nfDM nfM004 = 0 := by ext <;> simp [nfDM, nfM004]
      rw [map_smul, hdm, smul_zero, zero_add, smul_zero])

private noncomputable def nfL : Subcomodule ℤ NonFlatC NonFlatM :=
  Subcomodule.ofSubmodule nfL_sub (fun m hm ↦ by
    have hinv : ∀ x ∈ nfL_sub, nfProj1 x ∈ nfL_sub ∧ nfDM x ∈ nfL_sub := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem y hy =>
        rcases hy with rfl | rfl
        · exact ⟨nfProj1_m01.symm ▸ Submodule.subset_span (Set.mem_insert nfM01 _),
            nfDM_m01.symm ▸ add_mem
              (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton nfM10)))
              (Submodule.subset_span (Set.mem_insert nfM01 _))⟩
        · exact ⟨nfProj1_m10.symm ▸
              Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton nfM10)),
            nfDM_m10.symm ▸ Submodule.subset_span (Set.mem_insert nfM01 _)⟩
      | zero => rw [map_zero, map_zero]; exact ⟨zero_mem _, zero_mem _⟩
      | add x y _ _ ihx ihy =>
        rw [map_add, map_add]; exact ⟨add_mem ihx.1 ihy.1, add_mem ihx.2 ihy.2⟩
      | smul r x _ ihx =>
        rw [map_smul, map_smul]
        exact ⟨Submodule.smul_mem _ r ihx.1, Submodule.smul_mem _ r ihx.2⟩
    exact nf_coact_mem_of nfL_sub
      (fun x hx ↦ ⟨nfProj1 x, (hinv x hx).1, 0, by simp⟩)
      (fun x hx ↦ ⟨nfDM x, (hinv x hx).2, 0, by simp⟩) hm)

private noncomputable def nfN : Subcomodule ℤ NonFlatC NonFlatM :=
  Subcomodule.ofSubmodule nfN_sub (fun m hm ↦ by
    have hinv : ∀ x ∈ nfN_sub,
        (∃ s ∈ nfN_sub, ∃ m' : NonFlatM, nfProj1 x = s + (2 : ℤ) • m') ∧
        (∃ s ∈ nfN_sub, ∃ m' : NonFlatM, nfDM x = s + (2 : ℤ) • m') := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem y hy =>
        rcases hy with rfl | rfl
        · refine ⟨⟨nfM01, Submodule.subset_span (Set.mem_insert nfM01 _), 0, by
              rw [nfProj1_m01, smul_zero, add_zero]⟩,
            ⟨nfM01 + nfM102, add_mem (Submodule.subset_span (Set.mem_insert nfM01 _))
              (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton nfM102))),
              ((0, 0), 7), by
              (ext <;> simp [nfDM, nfM01, nfM102]); rfl⟩⟩
        · refine ⟨⟨nfM102, Submodule.subset_span (Set.mem_insert_of_mem _
              (Set.mem_singleton nfM102)), ((0, 0), 7), by
              (ext <;> simp [nfProj1, nfM102]); rfl⟩,
            ⟨nfM01, Submodule.subset_span (Set.mem_insert nfM01 _), 0, by
              ext <;> simp [nfDM, nfM102, nfM01]⟩⟩
      | zero =>
        rw [map_zero, map_zero]
        exact ⟨⟨0, zero_mem _, 0, by simp⟩, ⟨0, zero_mem _, 0, by simp⟩⟩
      | add x y _ _ ihx ihy =>
        rcases ihx with ⟨⟨s₁, hs₁, m₁, hm₁⟩, ⟨t₁, ht₁, n₁, hn₁⟩⟩
        rcases ihy with ⟨⟨s₂, hs₂, m₂, hm₂⟩, ⟨t₂, ht₂, n₂, hn₂⟩⟩
        refine ⟨⟨s₁ + s₂, add_mem hs₁ hs₂, m₁ + m₂, ?_⟩,
          ⟨t₁ + t₂, add_mem ht₁ ht₂, n₁ + n₂, ?_⟩⟩
        · rw [map_add, hm₁, hm₂, smul_add]; abel
        · rw [map_add, hn₁, hn₂, smul_add]; abel
      | smul r x _ ihx =>
        rcases ihx with ⟨⟨s, hs, m', hm'⟩, ⟨t, ht, n', hn'⟩⟩
        refine ⟨⟨r • s, Submodule.smul_mem _ r hs, r • m', ?_⟩,
          ⟨r • t, Submodule.smul_mem _ r ht, r • n', ?_⟩⟩
        · rw [map_smul, hm', smul_add, smul_comm]
        · rw [map_smul, hn', smul_add, smul_comm]
    exact nf_coact_mem_of nfN_sub (fun x hx ↦ (hinv x hx).1) (fun x hx ↦ (hinv x hx).2) hm)

private noncomputable def nfP : Subcomodule ℤ NonFlatC NonFlatM :=
  Subcomodule.ofSubmodule nfP_sub (fun m hm ↦ by
    have hinv : ∀ x ∈ nfP_sub, nfProj1 x ∈ nfP_sub ∧ nfDM x ∈ nfP_sub := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem y hy =>
        rcases hy with rfl | rfl | rfl
        · exact ⟨nfProj1_m01.symm ▸ Submodule.subset_span (Set.mem_insert nfM01 _),
            nfDM_m01.symm ▸ add_mem
              (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert nfM10 _)))
              (Submodule.subset_span (Set.mem_insert nfM01 _))⟩
        · exact ⟨nfProj1_m10.symm ▸
              Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert nfM10 _)),
            nfDM_m10.symm ▸ Submodule.subset_span (Set.mem_insert nfM01 _)⟩
        · exact ⟨nfProj1_m002.symm ▸ zero_mem _, nfDM_m002.symm ▸ zero_mem _⟩
      | zero => rw [map_zero, map_zero]; exact ⟨zero_mem _, zero_mem _⟩
      | add x y _ _ ihx ihy =>
        rw [map_add, map_add]; exact ⟨add_mem ihx.1 ihy.1, add_mem ihx.2 ihy.2⟩
      | smul r x _ ihx =>
        rw [map_smul, map_smul]
        exact ⟨Submodule.smul_mem _ r ihx.1, Submodule.smul_mem _ r ihx.2⟩
    exact nf_coact_mem_of nfP_sub
      (fun x hx ↦ ⟨nfProj1 x, (hinv x hx).1, 0, by simp⟩)
      (fun x hx ↦ ⟨nfDM x, (hinv x hx).2, 0, by simp⟩) hm)

private theorem two_smul_zmod2 (x : ZMod 2) : (2 : ℤ) • x = 0 := by
  rw [two_zsmul]
  rcases zmod2_cases x with rfl | rfl
  · rfl
  · decide

private theorem three_smul_zmod8 (x : ZMod 8) : (3 : ℤ) • x = x + x + x := by
  rw [show (3 : ℤ) = 2 + 1 from rfl, add_smul, two_zsmul, one_smul]

private theorem four_smul_zmod8 (x : ZMod 8) : (4 : ℤ) • x = x + x + x + x := by
  rw [show (4 : ℤ) = 2 + 2 from rfl, add_smul, two_zsmul]; abel

private theorem mem_nfK_iff {m : NonFlatM} :
    m ∈ nfK ↔ m.1 = (0, 0) ∧ (m.2 = 0 ∨ m.2 = 4) := by
  change m ∈ nfK_sub ↔ _
  refine ⟨fun hm ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
  · obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hm
    have h4 : (2 : ℤ) • (4 : ZMod 8) = 0 := by rw [two_zsmul]; rfl
    have hr : r = (r / 2) * 2 + r % 2 := by omega
    have hmod : r % 2 = 0 ∨ r % 2 = 1 := by omega
    refine ⟨by ext <;> simp [nfM004], ?_⟩
    change r • (4 : ZMod 8) = 0 ∨ r • (4 : ZMod 8) = 4
    rw [hr, add_smul, mul_smul, h4, smul_zero, zero_add]
    rcases hmod with h0 | h1
    · rw [h0]; exact Or.inl (zero_smul ℤ _)
    · rw [h1]; exact Or.inr (one_smul ℤ _)
  · rcases h2 with h2 | h2
    · rw [show m = 0 from Prod.ext h1 h2]; exact zero_mem _
    · rw [show m = nfM004 from Prod.ext h1 h2]
      exact Submodule.subset_span (Set.mem_singleton nfM004)

private theorem mem_nfL_iff {m : NonFlatM} : m ∈ nfL ↔ m.2 = 0 := by
  change m ∈ nfL_sub ↔ _
  refine ⟨fun hm ↦ ?_, fun hm ↦ ?_⟩
  · induction hm using Submodule.span_induction with
    | mem y hy => rcases hy with rfl | rfl <;> rfl
    | zero => rfl
    | add _ _ _ _ ih₁ ih₂ => exact show _ + _ = 0 by rw [ih₁, ih₂, add_zero]
    | smul r y _ ih =>
      change r • y.2 = 0
      rw [ih, smul_zero]
  · rcases m with ⟨⟨a, b⟩, c⟩
    dsimp only at hm; subst hm
    have ha01 := zmod2_cases a
    have hb01 := zmod2_cases b
    have hdecomp : ((a, b), (0 : ZMod 8)) =
        (if b = 0 then (0 : ℤ) else 1) • nfM01 + (if a = 0 then (0 : ℤ) else 1) • nfM10 := by
      rcases ha01 with rfl | rfl <;> rcases hb01 with rfl | rfl <;>
        ext <;> simp [nfM01, nfM10]
    rw [hdecomp]
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert nfM01 _)))
      (Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton nfM10))))

private theorem mem_nfN_iff {m : NonFlatM} :
    m ∈ nfN ↔ (m.1.1 = 0 ∧ (m.2 = 0 ∨ m.2 = 4)) ∨ (m.1.1 = 1 ∧ (m.2 = 2 ∨ m.2 = 6)) := by
  change m ∈ nfN_sub ↔ _
  have hadd : ∀ {x y : NonFlatM},
      ((x.1.1 = 0 ∧ (x.2 = 0 ∨ x.2 = 4)) ∨ (x.1.1 = 1 ∧ (x.2 = 2 ∨ x.2 = 6))) →
      ((y.1.1 = 0 ∧ (y.2 = 0 ∨ y.2 = 4)) ∨ (y.1.1 = 1 ∧ (y.2 = 2 ∨ y.2 = 6))) →
      (((x + y).1.1 = 0 ∧ ((x + y).2 = 0 ∨ (x + y).2 = 4)) ∨
        ((x + y).1.1 = 1 ∧ ((x + y).2 = 2 ∨ (x + y).2 = 6))) := by
    intro x y hx hy
    rcases hx with ⟨hx1, hx2 | hx2⟩ | ⟨hx1, hx2 | hx2⟩ <;>
      rcases hy with ⟨hy1, hy2 | hy2⟩ | ⟨hy1, hy2 | hy2⟩ <;>
      simp only [Prod.fst_add, Prod.snd_add, hx1, hx2, hy1, hy2] <;>
      first
      | exact Or.inl ⟨rfl, Or.inl rfl⟩
      | exact Or.inl ⟨rfl, Or.inr rfl⟩
      | exact Or.inr ⟨rfl, Or.inl rfl⟩
      | exact Or.inr ⟨rfl, Or.inr rfl⟩
  refine ⟨fun hm ↦ ?_, fun hm ↦ ?_⟩
  · induction hm using Submodule.span_induction with
    | mem y hy =>
      rcases hy with rfl | rfl
      · exact Or.inl ⟨rfl, Or.inl rfl⟩
      · exact Or.inr ⟨rfl, Or.inl rfl⟩
    | zero => exact Or.inl ⟨rfl, Or.inl rfl⟩
    | add _ _ _ _ ihx ihy => exact hadd ihx ihy
    | smul r x _ ihx =>
      have h4 : (4 : ℤ) • x = 0 := by
        have hz2 : ∀ a : ZMod 2, (4 : ℤ) • a = 0 := fun a ↦ by
          rw [show (4 : ℤ) = 2 + 2 from rfl, add_smul, two_smul_zmod2, add_zero]
        rcases ihx with ⟨_, hx2 | hx2⟩ | ⟨_, hx2 | hx2⟩ <;>
          refine Prod.ext (Prod.ext (hz2 _) (hz2 _)) ?_ <;>
          · change (4 : ℤ) • x.2 = 0
            rw [hx2, four_smul_zmod8]; rfl
      have hr : r = (r / 4) * 4 + r % 4 := by omega
      rw [hr, add_smul, mul_smul, h4, smul_zero, zero_add]
      have hmod : r % 4 = 0 ∨ r % 4 = 1 ∨ r % 4 = 2 ∨ r % 4 = 3 := by omega
      rcases hmod with h0 | h1 | h2 | h3
      · rw [h0, zero_smul]; exact Or.inl ⟨rfl, Or.inl rfl⟩
      · rw [h1, one_smul]; exact ihx
      · rw [h2, two_zsmul]; exact hadd ihx ihx
      · rw [h3, show (3 : ℤ) • x = x + (x + x) from by
          rw [show (3 : ℤ) = 1 + 2 from rfl, add_smul, one_smul, two_zsmul]]
        exact hadd ihx (hadd ihx ihx)
  · rcases m with ⟨⟨a, b⟩, c⟩
    dsimp only at hm
    have hb01 := zmod2_cases b
    have hb : ((0, b), (0 : ZMod 8)) = (if b = 0 then (0 : ℤ) else 1) • nfM01 := by
      rcases hb01 with rfl | rfl <;> ext <;> simp [nfM01]
    have h01 : nfM01 ∈ nfN_sub := Submodule.subset_span (Set.mem_insert nfM01 _)
    have h102 : nfM102 ∈ nfN_sub :=
      Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton nfM102))
    have hsplit : ∀ k : ℤ, ((a, b), c) = ((0, b), 0) + k • nfM102 →
        ((a, b), c) ∈ nfN_sub := by
      intro k hk
      rw [hk, hb]
      exact add_mem (Submodule.smul_mem _ _ h01) (Submodule.smul_mem _ _ h102)
    rcases hm with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
    · exact hsplit 0 (by ext <;> simp [nfM102])
    · exact hsplit 2 (by ext <;> simp [nfM102] <;> rfl)
    · exact hsplit 1 (by ext <;> simp [nfM102])
    · exact hsplit 3 (by ext <;> simp [nfM102] <;> rfl)

private theorem mem_nfP_iff {m : NonFlatM} :
    m ∈ nfP ↔ m.2 = 0 ∨ m.2 = 2 ∨ m.2 = 4 ∨ m.2 = 6 := by
  change m ∈ nfP_sub ↔ _
  refine ⟨fun hm ↦ ?_, fun hm ↦ ?_⟩
  · induction hm using Submodule.span_induction with
    | mem y hy =>
      rcases hy with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    | zero => exact Or.inl rfl
    | add x y _ _ ihx ihy =>
      rcases ihx with hx | hx | hx | hx <;> rcases ihy with hy | hy | hy | hy <;>
        simp only [Prod.snd_add, hx, hy] <;>
        first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) |
          exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr rfl))
    | smul r x _ ihx =>
      have h4 : (4 : ℤ) • x.2 = 0 := by
        rcases ihx with hx | hx | hx | hx <;> rw [hx, four_smul_zmod8] <;> rfl
      have hr : r = (r / 4) * 4 + r % 4 := by omega
      change r • x.2 = 0 ∨ r • x.2 = 2 ∨ r • x.2 = 4 ∨ r • x.2 = 6
      rw [hr, add_smul, mul_smul, h4, smul_zero, zero_add]
      have hmod : r % 4 = 0 ∨ r % 4 = 1 ∨ r % 4 = 2 ∨ r % 4 = 3 := by omega
      rcases hmod with h0 | h1 | h2 | h3
      · rw [h0, zero_smul]; exact Or.inl rfl
      · rw [h1, one_smul]; exact ihx
      · rw [h2]; rcases ihx with hx | hx | hx | hx <;> rw [hx, two_zsmul] <;>
          first | exact Or.inl rfl | exact Or.inr (Or.inr (Or.inl rfl))
      · rw [h3]; rcases ihx with hx | hx | hx | hx <;> rw [hx, three_smul_zmod8] <;>
          first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) |
            exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr rfl))
  · rcases m with ⟨⟨a, b⟩, c⟩
    dsimp only at hm
    have h01 : nfM01 ∈ nfP_sub := Submodule.subset_span (Set.mem_insert nfM01 _)
    have h10 : nfM10 ∈ nfP_sub :=
      Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert nfM10 _))
    have h002 : nfM002 ∈ nfP_sub := Submodule.subset_span
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    have ha01 := zmod2_cases a
    have hb01 := zmod2_cases b
    have hpart : ((a, b), (0 : ZMod 8)) ∈ nfP_sub := by
      have hd : ((a, b), (0 : ZMod 8)) =
          (if b = 0 then (0 : ℤ) else 1) • nfM01 + (if a = 0 then (0 : ℤ) else 1) • nfM10 := by
        rcases ha01 with rfl | rfl <;> rcases hb01 with rfl | rfl <;>
          ext <;> simp [nfM01, nfM10]
      rw [hd]
      exact add_mem (Submodule.smul_mem _ _ h01) (Submodule.smul_mem _ _ h10)
    have hbuild : ∀ k : ℤ, c = k • (2 : ZMod 8) → ((a, b), c) ∈ nfP_sub := by
      intro k hk
      have heq : ((a, b), c) = ((a, b), 0) + k • nfM002 := by
        ext <;> simp [nfM002, hk]
      rw [heq]
      exact add_mem hpart (Submodule.smul_mem _ _ h002)
    rcases hm with rfl | rfl | rfl | rfl
    · exact hbuild 0 (by simp)
    · exact hbuild 1 (by simp)
    · exact hbuild 2 (by rw [two_zsmul]; rfl)
    · exact hbuild 3 (by simp; rfl)

private theorem two_smul_nfM_eq_m004 {m : NonFlatM} (hm : m.2 = 2 ∨ m.2 = 6) :
    (2 : ℤ) • m = nfM004 := by
  have ha01 := zmod2_cases m.1.1
  have hb01 := zmod2_cases m.1.2
  rw [two_zsmul]
  rcases ha01 with ha | ha <;> rcases hb01 with hb | hb <;> rcases hm with hc | hc <;>
    ext <;> simp [ha, hb, hc, nfM004] <;> rfl

private theorem nfM004_ne_zero : nfM004 ≠ 0 := by
  simp only [nfM004]
  exact (by decide : (((0, 0), 4) : NonFlatM) ≠ 0)

private theorem nfN_isEssentialIn_nfP : nfN.IsEssentialIn nfP := by
  refine ⟨fun x hx ↦ mem_nfP_iff.mpr ?_, fun S hSP hS0 hSN ↦ hS0 ?_⟩
  · rcases mem_nfN_iff.mp hx with ⟨_, h | h⟩ | ⟨_, h | h⟩ <;> simp [h]
  · refine eq_bot_iff.mpr fun m hm ↦ ?_
    by_contra hm0
    have hmP := mem_nfP_iff.mp (hSP hm)
    have h01 : ∀ c' : ZMod 8, ((0, 1), c') ∈ S → (S.toSubmodule ⊓ nfN.toSubmodule) ≠ ⊥ := by
      intro c' hc' hbot
      rcases mem_nfP_iff.mp (hSP hc') with h | h | h | h
      · have hit : ((0, 1), c') ∈ S.toSubmodule ⊓ nfN.toSubmodule :=
          Submodule.mem_inf.mpr ⟨hc', mem_nfN_iff.mpr (Or.inl ⟨rfl, Or.inl h⟩)⟩
        rw [hbot] at hit
        have h0 := (Submodule.mem_bot (R := ℤ)).mp hit
        simp at h0
      · have hit : nfM004 ∈ S.toSubmodule ⊓ nfN.toSubmodule := Submodule.mem_inf.mpr
          ⟨two_smul_nfM_eq_m004 (Or.inl h) ▸ S.toSubmodule.smul_mem (2 : ℤ) hc',
            mem_nfN_iff.mpr (Or.inl ⟨rfl, Or.inr rfl⟩)⟩
        rw [hbot] at hit
        exact nfM004_ne_zero ((Submodule.mem_bot (R := ℤ)).mp hit)
      · have hit : ((0, 1), c') ∈ S.toSubmodule ⊓ nfN.toSubmodule :=
          Submodule.mem_inf.mpr ⟨hc', mem_nfN_iff.mpr (Or.inl ⟨rfl, Or.inr h⟩)⟩
        rw [hbot] at hit
        have h0 := (Submodule.mem_bot (R := ℤ)).mp hit
        simp at h0
      · have hit : nfM004 ∈ S.toSubmodule ⊓ nfN.toSubmodule := Submodule.mem_inf.mpr
          ⟨two_smul_nfM_eq_m004 (Or.inr h) ▸ S.toSubmodule.smul_mem (2 : ℤ) hc',
            mem_nfN_iff.mpr (Or.inl ⟨rfl, Or.inr rfl⟩)⟩
        rw [hbot] at hit
        exact nfM004_ne_zero ((Submodule.mem_bot (R := ℤ)).mp hit)
    have ha01 := zmod2_cases m.1.1
    have hb01 := zmod2_cases m.1.2
    rcases hmP with hm2 | hm2 | hm2 | hm2
    · rcases ha01 with ha | ha <;> rcases hb01 with hb | hb
      · exact hm0 (Prod.ext (Prod.ext ha hb) hm2)
      · have hm' : m = ((0, 1), m.2) := Prod.ext (Prod.ext ha hb) rfl
        exact absurd hSN (h01 m.2 (hm' ▸ hm))
      · obtain ⟨c', hc'⟩ := nf_step S hm
        rw [ha, hb] at hc'
        exact absurd hSN (h01 c' hc')
      · obtain ⟨c₁, hc₁⟩ := nf_step S hm
        obtain ⟨c₂, hc₂⟩ := nf_step S hc₁
        rw [ha, hb] at hc₂
        exact absurd hSN (h01 c₂ hc₂)
    · have hit : nfM004 ∈ S.toSubmodule ⊓ nfN.toSubmodule := Submodule.mem_inf.mpr
        ⟨two_smul_nfM_eq_m004 (Or.inl hm2) ▸ S.toSubmodule.smul_mem (2 : ℤ) hm,
          mem_nfN_iff.mpr (Or.inl ⟨rfl, Or.inr rfl⟩)⟩
      rw [hSN] at hit; exact absurd ((Submodule.mem_bot (R := ℤ)).mp hit) nfM004_ne_zero
    · rcases ha01 with ha | ha <;> rcases hb01 with hb | hb
      · have hm' : m = nfM004 := Prod.ext (Prod.ext ha hb) hm2
        have hit : nfM004 ∈ S.toSubmodule ⊓ nfN.toSubmodule :=
          Submodule.mem_inf.mpr ⟨hm' ▸ hm, mem_nfN_iff.mpr (Or.inl ⟨rfl, Or.inr rfl⟩)⟩
        rw [hSN] at hit; exact absurd ((Submodule.mem_bot (R := ℤ)).mp hit) nfM004_ne_zero
      · have hm' : m = ((0, 1), m.2) := Prod.ext (Prod.ext ha hb) rfl
        exact absurd hSN (h01 m.2 (hm' ▸ hm))
      · obtain ⟨c', hc'⟩ := nf_step S hm
        rw [ha, hb] at hc'
        exact absurd hSN (h01 c' hc')
      · obtain ⟨c₁, hc₁⟩ := nf_step S hm
        obtain ⟨c₂, hc₂⟩ := nf_step S hc₁
        rw [ha, hb] at hc₂
        exact absurd hSN (h01 c₂ hc₂)
    · have hit : nfM004 ∈ S.toSubmodule ⊓ nfN.toSubmodule := Submodule.mem_inf.mpr
        ⟨two_smul_nfM_eq_m004 (Or.inr hm2) ▸ S.toSubmodule.smul_mem (2 : ℤ) hm,
          mem_nfN_iff.mpr (Or.inl ⟨rfl, Or.inr rfl⟩)⟩
      rw [hSN] at hit; exact absurd ((Submodule.mem_bot (R := ℤ)).mp hit) nfM004_ne_zero

private theorem nfL_inf_nfK : nfL.toSubmodule ⊓ nfK.toSubmodule = ⊥ := eq_bot_iff.mpr fun x hx ↦ by
  obtain ⟨hxL, hxK⟩ := Submodule.mem_inf.mp hx
  obtain ⟨h1, h2 | h2⟩ := mem_nfK_iff.mp hxK
  · exact (Submodule.mem_bot (R := ℤ)).mpr (Prod.ext h1 h2)
  · exact absurd ((mem_nfL_iff.mp hxL).symm.trans h2) (by decide)

/-- **Non-flat failure of relative-essentiality transitivity and Zorn maximality**: without
`[Module.Flat R C]`, there exist a `ℤ`-coalgebra `C`, a right `C`-comodule `M`, and subcomodules
`K, N, P` of `M` such that `K.IsEssentialIn N` and `N.IsEssentialIn P` hold, yet
`¬ K.IsEssentialIn P`; moreover `N` is maximal among subcomodules `H` satisfying `K.IsEssentialIn H`
while `¬ N.IsClosed`. -/
theorem exists_not_isEssentialIn_trans :
    ∃ (C : Type) (_ : AddCommGroup C) (_ : Module ℤ C) (_ : Coalgebra ℤ C)
      (M : Type) (_ : AddCommGroup M) (_ : Module ℤ M) (_ : Comodule ℤ C M)
      (K N P : Subcomodule ℤ C M),
      K.IsEssentialIn N ∧ N.IsEssentialIn P ∧ ¬ K.IsEssentialIn P ∧
        (∀ H : Subcomodule ℤ C M, N < H → ¬ K.IsEssentialIn H) ∧ ¬ N.IsClosed := by
  refine ⟨NonFlatC, inferInstance, inferInstance, nfCoalgebra,
    NonFlatM, inferInstance, inferInstance, nfComodule, nfK, nfN, nfP, ?_,
    nfN_isEssentialIn_nfP, ?_, ?_, ?_⟩
  · refine ⟨fun x hx ↦ mem_nfN_iff.mpr (Or.inl ?_), fun S hSN hS0 hSK ↦ hS0 ?_⟩
    · obtain ⟨h1, h2⟩ := mem_nfK_iff.mp hx
      exact ⟨congrArg Prod.fst h1, h2⟩
    · refine eq_bot_iff.mpr fun m hm ↦ ?_
      by_contra hm0
      have hmN := mem_nfN_iff.mp (hSN hm)
      have hb01 := zmod2_cases m.1.2
      have hit : nfM004 ∈ S.toSubmodule ⊓ nfK.toSubmodule := by
        refine Submodule.mem_inf.mpr ⟨?_, mem_nfK_iff.mpr ⟨rfl, Or.inr rfl⟩⟩
        rcases hmN with ⟨ha, hc | hc⟩ | ⟨_, hc | hc⟩
        · rcases hb01 with hb | hb
          · exact absurd (Prod.ext (Prod.ext ha hb) hc) hm0
          · obtain ⟨c', hc'⟩ := nf_step S hm
            have hstepN := mem_nfN_iff.mp (hSN hc')
            rcases hstepN with ⟨h1, _⟩ | ⟨_, hc'2⟩
            · dsimp only at h1; rw [hb] at h1; exact absurd h1 one_ne_zero
            · exact two_smul_nfM_eq_m004 hc'2 ▸ S.toSubmodule.smul_mem (2 : ℤ) hc'
        · rcases hb01 with hb | hb
          · exact (Prod.ext (Prod.ext ha hb) hc : m = nfM004) ▸ hm
          · obtain ⟨c', hc'⟩ := nf_step S hm
            have hstepN := mem_nfN_iff.mp (hSN hc')
            rcases hstepN with ⟨h1, _⟩ | ⟨_, hc'2⟩
            · dsimp only at h1; rw [hb] at h1; exact absurd h1 one_ne_zero
            · exact two_smul_nfM_eq_m004 hc'2 ▸ S.toSubmodule.smul_mem (2 : ℤ) hc'
        · exact two_smul_nfM_eq_m004 (Or.inl hc) ▸ S.toSubmodule.smul_mem (2 : ℤ) hm
        · exact two_smul_nfM_eq_m004 (Or.inr hc) ▸ S.toSubmodule.smul_mem (2 : ℤ) hm
      rw [hSK] at hit
      exact absurd ((Submodule.mem_bot (R := ℤ)).mp hit) nfM004_ne_zero
  · have hLP : nfL ≤ nfP := fun x hx ↦ mem_nfP_iff.mpr (Or.inl (mem_nfL_iff.mp hx))
    have hL0 : nfL ≠ ⊥ :=
      Subcomodule.ne_bot_iff.mpr ⟨nfM10, mem_nfL_iff.mpr rfl, by simp [nfM10]⟩
    intro hKP
    exact hL0 ((Subcomodule.isEssentialIn_iff_eq_bot.mp hKP).2 nfL hLP nfL_inf_nfK)
  · intro H hNH hKH
    obtain ⟨x, hxH, hxnN⟩ := IsConcreteLE.exists_of_lt hNH
    have h01H : nfM01 ∈ H := hNH.le (mem_nfN_iff.mpr (Or.inl ⟨rfl, Or.inl rfl⟩))
    have h102H : nfM102 ∈ H := hNH.le (mem_nfN_iff.mpr (Or.inr ⟨rfl, Or.inl rfl⟩))
    have h004H : nfM004 ∈ H := hNH.le (mem_nfN_iff.mpr (Or.inl ⟨rfl, Or.inr rfl⟩))
    let adj : NonFlatM :=
      (if x.1.2 = 0 then 0 else nfM01) + (if x.1.1 = 0 then 0 else nfM102)
    have hadjN : adj ∈ nfN := add_mem
      (by
        by_cases h : x.1.2 = 0
        · simp [h]
        · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h]
          exact mem_nfN_iff.mpr (Or.inl ⟨rfl, Or.inl rfl⟩))
      (by
        by_cases h : x.1.1 = 0
        · simp [h]
        · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h]
          exact mem_nfN_iff.mpr (Or.inr ⟨rfl, Or.inl rfl⟩))
    have hzH : x - adj ∈ H := sub_mem hxH (hNH.le hadjN)
    have hznN : x - adj ∉ nfN := fun h ↦ hxnN (by simpa using add_mem h hadjN)
    have hx11 := zmod2_cases x.1.1
    have hx12 := zmod2_cases x.1.2
    have hz1 : (x - adj).1 = (0, 0) := by
      rcases hx11 with ha | ha <;> rcases hx12 with hb | hb <;>
        ext <;> simp [adj, ha, hb, nfM01, nfM102]
    have hm002H : nfM002 ∈ H := by
      have hz_eq : x - adj = ((0, 0), (x - adj).2) := Prod.ext hz1 rfl
      rw [hz_eq] at hzH hznN
      rcases zmod8_cases (x - adj).2 with hc | hc | hc | hc | hc | hc | hc | hc
      · exfalso; rw [hc] at hznN; exact hznN (mem_nfN_iff.mpr (Or.inl ⟨rfl, Or.inl rfl⟩))
      · rw [hc] at hzH
        exact (show (2 : ℤ) • ((0, 0), (1 : ZMod 8)) = nfM002 by
          rw [two_zsmul]; (ext <;> simp [nfM002]); rfl) ▸ H.toSubmodule.smul_mem (2 : ℤ) hzH
      · rw [hc] at hzH; exact hzH
      · rw [hc] at hzH
        exact (show (2 : ℤ) • ((0, 0), (3 : ZMod 8)) + nfM004 = nfM002 by
          rw [two_zsmul]; (ext <;> simp [nfM004, nfM002]); rfl) ▸
          add_mem (H.toSubmodule.smul_mem (2 : ℤ) hzH) h004H
      · exfalso; rw [hc] at hznN; exact hznN (mem_nfN_iff.mpr (Or.inl ⟨rfl, Or.inr rfl⟩))
      · rw [hc] at hzH
        exact (show (2 : ℤ) • ((0, 0), (5 : ZMod 8)) = nfM002 by
          rw [two_zsmul]; (ext <;> simp [nfM002]); rfl) ▸ H.toSubmodule.smul_mem (2 : ℤ) hzH
      · rw [hc] at hzH
        exact (show ((0, 0), (6 : ZMod 8)) + nfM004 = nfM002 by
          (ext <;> simp [nfM004, nfM002]); rfl) ▸ add_mem hzH h004H
      · rw [hc] at hzH
        exact (show (2 : ℤ) • ((0, 0), (7 : ZMod 8)) + nfM004 = nfM002 by
          rw [two_zsmul]; (ext <;> simp [nfM004, nfM002]); rfl) ▸
          add_mem (H.toSubmodule.smul_mem (2 : ℤ) hzH) h004H
    have hm10H : nfM10 ∈ H :=
      (show nfM102 - nfM002 = nfM10 by ext <;> simp [nfM102, nfM002, nfM10]) ▸
        sub_mem h102H hm002H
    have hLH : nfL ≤ H := fun y hy ↦ by
      rcases y with ⟨⟨a, b⟩, c⟩
      have hc0 : c = 0 := mem_nfL_iff.mp hy
      subst hc0
      have ya01 := zmod2_cases a
      have yb01 := zmod2_cases b
      have hd : ((a, b), (0 : ZMod 8)) =
          (if b = 0 then (0 : ℤ) else 1) • nfM01 + (if a = 0 then (0 : ℤ) else 1) • nfM10 := by
        rcases ya01 with rfl | rfl <;> rcases yb01 with rfl | rfl <;>
          ext <;> simp [nfM01, nfM10]
      rw [hd]
      exact add_mem (H.toSubmodule.smul_mem _ h01H) (H.toSubmodule.smul_mem _ hm10H)
    have hL0 : nfL ≠ ⊥ :=
      Subcomodule.ne_bot_iff.mpr ⟨nfM10, mem_nfL_iff.mpr rfl, by simp [nfM10]⟩
    exact hL0 ((Subcomodule.isEssentialIn_iff_eq_bot.mp hKH).2 nfL hLH nfL_inf_nfK)
  · intro hCl
    have hEq := hCl nfP nfN_isEssentialIn_nfP
    have hm10P : nfM10 ∈ nfP := mem_nfP_iff.mpr (Or.inl rfl)
    rw [← hEq] at hm10P
    have hm10N := mem_nfN_iff.mp hm10P
    simp only [nfM10, one_ne_zero, false_and, true_and] at hm10N
    rcases hm10N with h | h <;> exact absurd h (by decide)

end NonFlatTransitivityCounterexample

section QuasiContinuousSemiring
variable {R : Type u} {C : Type v} {M : Type w} [CommSemiring R]
  [AddCommMonoid C] [Module R C] [Coalgebra R C] [AddCommMonoid M] [Module R M] [Comodule R C M]

/-- `M` is quasi-continuous iff `M` is CS and satisfies `(CM₃)`. -/
theorem isQuasiContinuousComodule_iff_isCSComodule_and_hasCM3 :
    Comodule.IsQuasiContinuousComodule R C M ↔
      Comodule.IsCSComodule R C M ∧ Comodule.HasCM3 R C M := by
  rw [Comodule.isQuasiContinuousComodule_iff, Comodule.isCSComodule_iff]

/-- Every quasi-continuous comodule is a CS comodule. -/
theorem isCSComodule_of_isQuasiContinuousComodule [h : Comodule.IsQuasiContinuousComodule R C M] :
    Comodule.IsCSComodule R C M := h.toIsCSComodule

end QuasiContinuousSemiring

section ContinuousHierarchyAndIdempotents
variable {R : Type u} {C : Type v} {M : Type w} [CommRing R]
  [AddCommMonoid C] [Module R C] [Coalgebra R C] [Module.Flat R C]
  [AddCommGroup M] [Module R M] [Comodule R C M]

private theorem map_subtype_inf_eq (E : Subcomodule R C M) (A B : Subcomodule R C E) :
    (A ⊓ B).map E.subtype = A.map E.subtype ⊓ B.map E.subtype := by
  ext m; simp only [Subcomodule.mem_map, Subcomodule.mem_inf, Subcomodule.subtype_apply]
  exact ⟨fun ⟨x, ⟨hxA, hxB⟩, hxm⟩ ↦ ⟨⟨x, hxA, hxm⟩, ⟨x, hxB, hxm⟩⟩,
    fun ⟨⟨x, hxA, hxm⟩, ⟨y, hyB, hym⟩⟩ ↦
      ⟨x, ⟨hxA, Subtype.ext (hxm.trans hym.symm) ▸ hyB⟩, hxm⟩⟩

private noncomputable def subtypeMapEquiv (E : Subcomodule R C M) (S : Subcomodule R C E) :
    Comodule.Equiv R C S (S.map E.subtype) :=
  Comodule.Equiv.ofBijective
    ((E.subtype.comp S.subtype).codRestrict (S.map E.subtype) fun s ↦
      Subcomodule.mem_map.mpr
        ⟨s.1, s.2, by rw [Comodule.Hom.comp_apply, S.subtype_apply, E.subtype_apply]⟩)
    ⟨fun x y hxy ↦ Subtype.ext <| Subtype.ext <| by
        simpa only [Comodule.Hom.codRestrict_apply, Comodule.Hom.comp_apply,
          Subcomodule.subtype_apply] using congrArg Subtype.val hxy,
      fun b ↦ let ⟨s, hs, hsb⟩ := Subcomodule.mem_map.mp b.2
        ⟨⟨s, hs⟩, Subtype.ext <| by
          simpa only [Comodule.Hom.codRestrict_apply, Comodule.Hom.comp_apply,
            Subcomodule.subtype_apply] using hsb⟩⟩

private theorem isCompl_of_disjoint_isCompl_sup {Q₁ Q₂ Q₃ : Subcomodule R C M}
    (hDisj : Disjoint Q₁ Q₂) (hCompl : IsCompl (Q₁ ⊔ Q₂) Q₃) : IsCompl Q₁ (Q₂ ⊔ Q₃) := by
  refine isCompl_iff.mpr ⟨disjoint_iff.mpr (eq_bot_iff.mpr fun m hm ↦ ?_),
    codisjoint_iff.mpr (by rw [← sup_assoc, hCompl.codisjoint.eq_top])⟩
  obtain ⟨hm₁, hm₂₃⟩ := Subcomodule.mem_inf.mp hm
  obtain ⟨q₂, hq₂, q₃, hq₃, rfl⟩ := Subcomodule.mem_sup.mp hm₂₃
  have hq₃0 : q₃ = 0 := Subcomodule.mem_bot.mp (disjoint_iff.mp hCompl.disjoint ▸
    Subcomodule.mem_inf.mpr ⟨(add_sub_cancel_left q₂ q₃) ▸
      sub_mem (Subcomodule.le_def.mp le_sup_left hm₁)
        (Subcomodule.le_def.mp le_sup_right hq₂), hq₃⟩)
  rw [hq₃0, add_zero] at hm₁ ⊢
  exact disjoint_iff.mp hDisj ▸ Subcomodule.mem_inf.mpr ⟨hm₁, hq₂⟩

/-- Intrinsic `IsCompl` and `comap` characterization of `(CM₁)` over a flat coalgebra. -/
theorem hasCM1_iff_forall_exists_isCompl_and_comap_isEssential :
    Comodule.HasCM1 R C M ↔ ∀ A : Subcomodule R C M, ∃ K K' : Subcomodule R C M,
      IsCompl K K' ∧ A ≤ K ∧ (A.comap K.subtype).IsEssential := by
  rw [Comodule.hasCM1_iff]
  refine forall_congr' fun A ↦ ⟨fun ⟨K, hK, hEss⟩ ↦ ?_, fun ⟨K, K', hKK', hAK, hEss⟩ ↦ ?_⟩
  · obtain ⟨K', hKK'⟩ := Subcomodule.isSummand_iff_exists_isCompl.mp hK
    exact ⟨K, K', hKK', hEss.1, (Subcomodule.isEssentialIn_iff_comap_subtype hEss.1).mp hEss⟩
  · exact ⟨K, Subcomodule.isSummand_iff_exists_isCompl.mpr ⟨K', hKK'⟩,
      (Subcomodule.isEssentialIn_iff_comap_subtype hAK).mpr hEss⟩

/-- Explicit `IsCompl` and `Comodule.Equiv` characterization of `(CM₂)` over a flat coalgebra. -/
theorem hasCM2_iff_forall_isCompl_equiv :
    Comodule.HasCM2 R C M ↔ ∀ A K K' : Subcomodule R C M, IsCompl K K' → Comodule.Equiv R C A K →
      ∃ A' : Subcomodule R C M, IsCompl A A' := by
  rw [Comodule.hasCM2_iff]
  refine ⟨fun h A K K' hKK' eAK ↦ Subcomodule.isSummand_iff_exists_isCompl.mp
      (h A K (Subcomodule.isSummand_iff_exists_isCompl.mpr ⟨K', hKK'⟩) ⟨eAK⟩),
    fun h A K hK ⟨eAK⟩ ↦ ?_⟩
  obtain ⟨K', hKK'⟩ := Subcomodule.isSummand_iff_exists_isCompl.mp hK
  exact Subcomodule.isSummand_iff_exists_isCompl.mpr (h A K K' hKK' eAK)

/-- `{0}`-intersection characterization of `(CM₃)` over a flat coalgebra. -/
theorem hasCM3_iff_forall_inter_eq_singleton_zero :
    Comodule.HasCM3 R C M ↔ ∀ N₁ N₂ : Subcomodule R C M, N₁.IsSummand → N₂.IsSummand →
      (N₁ : Set M) ∩ (N₂ : Set M) = {(0 : M)} → (N₁ ⊔ N₂).IsSummand :=
  (Comodule.hasCM3_iff R C M).trans <| forall_congr' fun N₁ ↦ forall_congr' fun N₂ ↦
    imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ imp_congr_left <| by
      rw [inter_coe_eq_singleton_zero_iff, ← Subcomodule.inf_toSubmodule,
        Subcomodule.toSubmodule_eq_bot, disjoint_iff]

/-- `M` is continuous iff `M` is CS and satisfies `(CM₂)`. -/
theorem isContinuousComodule_iff_isCSComodule_and_hasCM2 :
    Comodule.IsContinuousComodule R C M ↔
      Comodule.IsCSComodule R C M ∧ Comodule.HasCM2 R C M := by
  rw [Comodule.isContinuousComodule_iff, Comodule.isCSComodule_iff]

/-- Every continuous comodule is a CS comodule. -/
theorem isCSComodule_of_isContinuousComodule [h : Comodule.IsContinuousComodule R C M] :
    Comodule.IsCSComodule R C M := h.toIsCSComodule

/-- Direct summands inherit condition `(CM₂)` over a flat coalgebra. -/
theorem hasCM2_of_isSummand (hM : Comodule.HasCM2 R C M) {E : Subcomodule R C M}
    (hE : E.IsSummand) : Comodule.HasCM2 R C E := by
  rw [Comodule.hasCM2_iff]; intro A' K' hK' ⟨eAK⟩
  have hK := (Subcomodule.isSummand_comap_subtype_iff hE (Subcomodule.map_subtype_le E K')).mp
    (by rwa [Subcomodule.comap_map_subtype])
  have hA := (Subcomodule.isSummand_comap_subtype_iff hE (Subcomodule.map_subtype_le E A')).mpr
    (hM (A'.map E.subtype) (K'.map E.subtype) hK
      ⟨(subtypeMapEquiv E A').symm.trans (eAK.trans (subtypeMapEquiv E K'))⟩)
  rwa [Subcomodule.comap_map_subtype] at hA

/-- Direct summands inherit condition `(CM₃)` over a flat coalgebra. -/
theorem hasCM3_of_isSummand (hM : Comodule.HasCM3 R C M) {E : Subcomodule R C M}
    (hE : E.IsSummand) : Comodule.HasCM3 R C E := by
  rw [Comodule.hasCM3_iff]; intro N₁' N₂' hN₁' hN₂' hdisj'
  have hN₁E := Subcomodule.map_subtype_le E N₁'; have hN₂E := Subcomodule.map_subtype_le E N₂'
  have hN₁ := (Subcomodule.isSummand_comap_subtype_iff hE hN₁E).mp
    (by rwa [Subcomodule.comap_map_subtype])
  have hN₂ := (Subcomodule.isSummand_comap_subtype_iff hE hN₂E).mp
    (by rwa [Subcomodule.comap_map_subtype])
  have hdisj : Disjoint (N₁'.map E.subtype) (N₂'.map E.subtype) := by
    rw [disjoint_iff, ← map_subtype_inf_eq, disjoint_iff.mp hdisj', Subcomodule.map_bot]
  have hsup := (Subcomodule.isSummand_comap_subtype_iff hE (sup_le hN₁E hN₂E)).mpr
    (hM (N₁'.map E.subtype) (N₂'.map E.subtype) hN₁ hN₂ hdisj)
  rwa [← Subcomodule.map_sup, Subcomodule.comap_map_subtype] at hsup

/-- Any complementary summand `E` in `IsCompl E X` of a CS comodule is CS. -/
theorem isCSComodule_of_isCompl [Comodule.IsCSComodule R C M] {E X : Subcomodule R C M}
    (hEX : IsCompl E X) : Comodule.IsCSComodule R C E :=
  Comodule.IsCSComodule.of_isSummand (Subcomodule.isSummand_iff_exists_isCompl.mpr ⟨X, hEX⟩)

/-- Any complementary summand `E` in `IsCompl E X` of a quasi-continuous comodule is
quasi-continuous. -/
theorem isQuasiContinuousComodule_of_isCompl [Comodule.IsQuasiContinuousComodule R C M]
    {E X : Subcomodule R C M} (hEX : IsCompl E X) : Comodule.IsQuasiContinuousComodule R C E :=
  Comodule.IsQuasiContinuousComodule.of_isSummand
    (Subcomodule.isSummand_iff_exists_isCompl.mpr ⟨X, hEX⟩)

/-- Any complementary summand `E` in `IsCompl E X` of a continuous comodule is continuous. -/
theorem isContinuousComodule_of_isCompl [Comodule.IsContinuousComodule R C M]
    {E X : Subcomodule R C M} (hEX : IsCompl E X) : Comodule.IsContinuousComodule R C E :=
  Comodule.IsContinuousComodule.of_isSummand
    (Subcomodule.isSummand_iff_exists_isCompl.mpr ⟨X, hEX⟩)

/-- Disjoint closed subcomodules `Q₁, Q₂` of a quasi-continuous comodule over a flat coalgebra
admit `Q₃` with `IsCompl (Q₁ ⊔ Q₂) Q₃` and `IsCompl Q₁ (Q₂ ⊔ Q₃)`. -/
theorem exists_isCompl_sup_of_isClosed_disjoint
    [hM : Comodule.IsQuasiContinuousComodule R C M] {Q₁ Q₂ : Subcomodule R C M}
    (hQ₁ : Q₁.IsClosed) (hQ₂ : Q₂.IsClosed) (hDisj : Disjoint Q₁ Q₂) :
    ∃ Q₃ : Subcomodule R C M, IsCompl (Q₁ ⊔ Q₂) Q₃ ∧ IsCompl Q₁ (Q₂ ⊔ Q₃) := by
  have hCS := Comodule.isCSComodule_iff_forall_isClosed_isSummand.mp hM.toIsCSComodule
  obtain ⟨Q₃, hQ₁₂₃⟩ := Subcomodule.isSummand_iff_exists_isCompl.mp
    (hM.hasCM3 Q₁ Q₂ (hCS Q₁ hQ₁) (hCS Q₂ hQ₂) hDisj)
  exact ⟨Q₃, hQ₁₂₃, isCompl_of_disjoint_isCompl_sup hDisj hQ₁₂₃⟩

/-- **Closed-triple projection extension of subcomodule idempotents**: every idempotent
`e : Comodule.End R C N` on `N : Subcomodule R C M` of a quasi-continuous comodule `M` over a
flat coalgebra extends via a closed decomposition `M = Q₁ ⊕ Q₂ ⊕ Q₃` and projection
`π : Comodule.Hom R C M Q₁`. -/
theorem exists_closed_triple_projection_extends
    [Comodule.IsQuasiContinuousComodule R C M] (N : Subcomodule R C M)
    {e : Comodule.End R C N} (he : IsIdempotentElem e) :
    ∃ (Q₁ Q₂ Q₃ : Subcomodule R C M) (π : Comodule.Hom R C M Q₁),
      Q₁.IsClosed ∧ Q₂.IsClosed ∧ e.range.map N.subtype ≤ Q₁ ∧ (1 - e).range.map N.subtype ≤ Q₂ ∧
      Disjoint Q₁ Q₂ ∧ (Q₁ ⊔ Q₂).IsEssential ∧ IsCompl (Q₁ ⊔ Q₂) Q₃ ∧ IsCompl Q₁ (Q₂ ⊔ Q₃) ∧
      π.ker = Q₂ ⊔ Q₃ ∧ IsIdempotentElem (Q₁.subtype.comp π : Comodule.End R C M) ∧
      (Q₁.subtype.comp π : Comodule.End R C M).comp N.subtype = N.subtype.comp e := by
  have hPeirce : IsCompl (1 - e).range e.range :=
    Comodule.End.ker_eq_range_one_sub he ▸ Comodule.End.isCompl_ker_range he
  have hDisjN : Disjoint (e.range.map N.subtype) ((1 - e).range.map N.subtype) := by
    rw [disjoint_iff, ← map_subtype_inf_eq, disjoint_iff.mp hPeirce.symm.disjoint,
      Subcomodule.map_bot]
  obtain ⟨Q₁, Q₂, hQ₁Cl, hQ₂Cl, hN₁Q₁, hN₂Q₂, hDisjQ, hEssQ, _⟩ :=
    exists_isClosed_enlargements_of_disjoint hDisjN
  obtain ⟨Q₃, hCompl₁₂₃, hCompl₁⟩ :=
    exists_isCompl_sup_of_isClosed_disjoint hQ₁Cl hQ₂Cl hDisjQ
  have hComplSub : IsCompl Q₁.toSubmodule (Q₂ ⊔ Q₃).toSubmodule :=
    Subcomodule.isCompl_toSubmodule.mpr hCompl₁
  let p : Comodule.End R C M := Q₁.projection (Q₂ ⊔ Q₃) hComplSub
  let π : Comodule.Hom R C M Q₁ := p.codRestrict Q₁ (Q₁.projection_apply_mem hComplSub)
  have hsub_π : (Q₁.subtype.comp π : Comodule.End R C M) = p :=
    Comodule.Hom.subtype_comp_codRestrict p Q₁ _
  have hker_π : π.ker = Q₂ ⊔ Q₃ := by
    ext m; rw [Comodule.Hom.mem_ker, Subtype.ext_iff, Comodule.Hom.codRestrict_apply,
      ZeroMemClass.coe_zero, ← Comodule.Hom.mem_ker, Q₁.ker_projection_eq (Q₂ ⊔ Q₃) hComplSub]
  refine ⟨Q₁, Q₂, Q₃, π, hQ₁Cl, hQ₂Cl, hN₁Q₁, hN₂Q₂, hDisjQ, hEssQ, hCompl₁₂₃, hCompl₁, hker_π,
    hsub_π.symm ▸ Q₁.isIdempotentElem_projection (Q₂ ⊔ Q₃) hComplSub,
    Comodule.Hom.ext fun n ↦ ?_⟩
  rw [hsub_π, Comodule.Hom.comp_apply, Comodule.Hom.comp_apply, Subcomodule.subtype_apply,
    Subcomodule.subtype_apply]
  have hsplit : (n : M) = (e n : M) + ((1 - e) n : M) := by
    rw [Comodule.End.sub_apply, Comodule.End.one_apply, AddSubgroupClass.coe_sub, add_sub_cancel]
  have hen : (e n : M) ∈ Q₁ := hN₁Q₁ (Subcomodule.mem_map.mpr
    ⟨e n, Comodule.Hom.mem_range_self e n, N.subtype_apply (e n)⟩)
  have h1en : ((1 - e) n : M) ∈ Q₂ ⊔ Q₃ := Subcomodule.le_def.mp le_sup_left
    (hN₂Q₂ (Subcomodule.mem_map.mpr
      ⟨(1 - e) n, Comodule.Hom.mem_range_self (1 - e) n, N.subtype_apply ((1 - e) n)⟩))
  rw [hsplit, map_add, Q₁.projection_apply_of_mem_left hComplSub hen,
    Q₁.projection_apply_of_mem_right hComplSub h1en, add_zero]

/-- **Idempotent extension on quasi-continuous comodules**: over a flat coalgebra `C`, every
idempotent `e : Comodule.End R C N` on any `N : Subcomodule R C M` of a quasi-continuous right
`C`-comodule `M` extends to an idempotent `e' : Comodule.End R C M` with
`e'.comp N.subtype = N.subtype.comp e` and `∀ n : N, e' n.1 = (e n).1`. -/
theorem exists_isIdempotentElem_extension
    [Comodule.IsQuasiContinuousComodule R C M] (N : Subcomodule R C M)
    {e : Comodule.End R C N} (he : IsIdempotentElem e) :
    ∃ e' : Comodule.End R C M, IsIdempotentElem e' ∧
      e'.comp N.subtype = N.subtype.comp e ∧ ∀ n : N, e' n.1 = (e n).1 := by
  obtain ⟨Q₁, Q₂, Q₃, π, _, _, _, _, _, _, _, _, _, he', hcomp⟩ :=
    exists_closed_triple_projection_extends N he
  refine ⟨Q₁.subtype.comp π, he', hcomp, fun n ↦ ?_⟩
  simpa only [Comodule.Hom.comp_apply, Subcomodule.subtype_apply] using
    Comodule.Hom.ext_iff.mp hcomp n

/-- **Idempotent extension on continuous comodules**: over a flat coalgebra `C`, every idempotent
`e : Comodule.End R C N` on any `N : Subcomodule R C M` of a continuous right `C`-comodule `M`
extends to an idempotent `e' : Comodule.End R C M` with `e'.comp N.subtype = N.subtype.comp e` and
`∀ n : N, e' n.1 = (e n).1`. -/
theorem exists_isIdempotentElem_extension_of_isContinuousComodule
    [Comodule.IsContinuousComodule R C M] (N : Subcomodule R C M)
    {e : Comodule.End R C N} (he : IsIdempotentElem e) :
    ∃ e' : Comodule.End R C M, IsIdempotentElem e' ∧
      e'.comp N.subtype = N.subtype.comp e ∧ ∀ n : N, e' n.1 = (e n).1 :=
  exists_isIdempotentElem_extension N he

end ContinuousHierarchyAndIdempotents

end Papers.arxiv_2204_03220
