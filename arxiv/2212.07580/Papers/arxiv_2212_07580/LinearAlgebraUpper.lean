module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Cosmin Pohoata, Lisa Sauermann, and Dmitrii Zakharov, "Sharp bounds for rainbow matchings in
hypergraphs", arXiv:2212.07580, https://arxiv.org/abs/2212.07580. Original paper copyright (c)
2022–2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2212_07580.Defs

import Papers.arxiv_2212_07580.LinearAlgebraBase

/-!
# Linear-Algebraic Upper Bounds for Rainbow Matchings

This module deduces both linear-algebraic upper bounds on the Aharoni–Berger extremal functions
`F(r, t)` and `f(r, t)` from the multilinear rank lemma and exterior-power criteria in
`Papers.arxiv_2212_07580.LinearAlgebraBase`.

## Main declarations

- `Papers.arxiv_2212_07580.exists_rainbowMatching_of_gt_mul_choose`: any `r`-uniform hypergraph
  with `N > (t - 1) * Nat.choose (t * r) r` matchings of size `t` (`2 ≤ t`) admits a rainbow
  matching of size `t`.
- `Papers.arxiv_2212_07580.not_avoidsRainbowMatching_of_gt_mul_choose`: non-avoidance above
  `(t - 1) * Nat.choose (t * r) r`.
- `Papers.arxiv_2212_07580.bddAbove_avoidsRainbowMatching`,
  `Papers.arxiv_2212_07580.bddAbove_partiteAvoidsRainbowMatching`: boundedness above of the
  avoidance sets for `2 ≤ t`.
- `Papers.arxiv_2212_07580.partiteRainbowMatchingEx_le_rainbowMatchingEx`: unconditional
  comparison `f(r, t) ≤ F(r, t)` for `2 ≤ t`.
- `Papers.arxiv_2212_07580.rainbowMatchingEx_le_mul_choose`: the Correia–Sudakov–Tomon bound
  `f(r, t) ≤ F(r, t) ≤ (t - 1) * Nat.choose (t * r) r` for `2 ≤ t` (including `r ≥ 2`).
- `Papers.arxiv_2212_07580.exists_rainbowMatching_partite_of_gt_mul_pow`: any `r`-partite
  `r`-uniform hypergraph (`2 ≤ t`) with `N > (t - 1) * t ^ r` matchings of size `t` admits a
  rainbow matching of size `t`.
- `Papers.arxiv_2212_07580.partiteRainbowMatchingEx_le_mul_pow`: the `r`-partite upper bound
  `f(r, t) ≤ (t - 1) * t ^ r` for `2 ≤ t` (in particular for `r ≥ 2`).

## Source correspondence

- `main.tex`:
  - `\label{thm-correia-sudakov-tomon}` (`lines 98–102` and `lines 619–622`):
    `Papers.arxiv_2212_07580.rainbowMatchingEx_le_mul_choose` (generalizes `r ≥ 2` to all `r`)
  - Upper bound of `\label{thm-fixed-t-f}` (`lines 120–123` and `lines 626–630`):
    `Papers.arxiv_2212_07580.partiteRainbowMatchingEx_le_mul_pow` (generalizes `r ≥ 2`)
-/

public section

namespace Papers.arxiv_2212_07580

open TauCeti (UniformHypergraph)
open TauCeti.UniformHypergraph Finset

/-! ### Correia–Sudakov–Tomon general `r`-uniform upper bound -/

section UniformUpper

private lemma mem_biUnion_id_of_mem {V : Type*} [DecidableEq V] {N : ℕ}
    {M : Fin N → Finset (Finset V)} {j : Fin N} {e : Finset V} (he : e ∈ M j) :
    e ⊆ (Finset.univ.biUnion M).biUnion id := by
  intro v hv
  exact Finset.mem_biUnion.mpr ⟨e, Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, he⟩, hv⟩

private lemma preimage_map_eq_self {V : Type*} {m : ℕ} (emb : Fin m ↪ V) {S : Finset V}
    (hS : (S : Set V) ⊆ Set.range emb) {e : Finset V} (he : e ⊆ S) :
    (e.preimage emb emb.injective.injOn).map emb = e := by
  ext v
  simp only [Finset.mem_map, Finset.mem_preimage]
  refine ⟨?_, fun hv ↦ ?_⟩
  · rintro ⟨x, hx, rfl⟩; exact hx
  · obtain ⟨x, rfl⟩ := hS (he hv)
    exact ⟨x, hv, rfl⟩

/-- Any `r`-uniform hypergraph (`2 ≤ t`) with `N > (t - 1) * Nat.choose (t * r) r` matchings of
size `t` admits a rainbow matching of size `t`. -/
theorem exists_rainbowMatching_of_gt_mul_choose {r t N : ℕ} {V : Type*}
    (ht : 2 ≤ t) {H : UniformHypergraph r V}
    {M : Fin N → Finset (Finset V)} (hM : ∀ j, IsSizedMatching H t (M j))
    (hN : (t - 1) * Nat.choose (t * r) r < N) :
    HasRainbowMatching t M := by
  classical
  let E : Finset (Finset V) := Finset.univ.biUnion M
  let S : Finset V := E.biUnion id
  let eS : S ≃ Fin S.card := S.equivFin
  let emb : Fin S.card ↪ V := eS.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have hSrange : (S : Set V) ⊆ Set.range emb := fun v hv ↦ ⟨eS ⟨v, hv⟩, by simp [emb]⟩
  let toFin : Finset V → Finset (Fin S.card) := fun e ↦ e.preimage emb emb.injective.injOn
  have htoFin_map : ∀ {j : Fin N} {e : Finset V}, e ∈ M j → (toFin e).map emb = e :=
    fun he ↦ preimage_map_eq_self emb hSrange (mem_biUnion_id_of_mem he)
  let edge : Fin N → Fin t → Finset V := fun j i ↦
    ((M j).equivFinOfCardEq (hM j).card_eq |>.symm i).1
  have hedge_mem : ∀ j i, edge j i ∈ M j := fun j i ↦
    ((M j).equivFinOfCardEq (hM j).card_eq |>.symm i).2
  have hedge_inj : ∀ j, Function.Injective (edge j) := fun j i₁ i₂ h ↦
    ((M j).equivFinOfCardEq (hM j).card_eq |>.symm).injective (Subtype.ext h)
  let edge' : Fin N → Fin t → Finset (Fin S.card) := fun j i ↦ toFin (edge j i)
  have hedge'_card : ∀ j i, (edge' j i).card = r := fun j i ↦ by
    rw [← Finset.card_map emb, htoFin_map (hedge_mem j i)]
    exact H.edge_card _ ((hM j).subset_edges (hedge_mem j i))
  have hedge'_disj : ∀ j, Pairwise (fun a c ↦ Disjoint (edge' j a) (edge' j c)) := by
    intro j a c hac
    rw [← Finset.disjoint_map emb, htoFin_map (hedge_mem j a), htoFin_map (hedge_mem j c)]
    exact (hM j).pairwise_disjoint (hedge_mem j a) (hedge_mem j c) (fun h ↦ hac (hedge_inj j h))
  let W := Fin (t * r) → ℚ
  let b : Module.Basis (Fin (t * r)) ℚ W := Pi.basisFun ℚ (Fin (t * r))
  let z : Fin S.card → W := fun m ↦ vandermondeVec ℚ (t * r) m.1
  have hz : ∀ f : Fin (t * r) → Fin S.card,
      Function.Injective f → LinearIndependent ℚ (z ∘ f) :=
    fun _ hf ↦ linearIndependent_vandermondeVec_fin hf
  let φ : (Fin t → ⋀[ℚ]^r W) →ₘₗ[ℚ] ℚ := wedgeTopMultilinear b
  let x : Fin N → Fin t → ⋀[ℚ]^r W := fun j i ↦
    edgeVec (R := ℚ) z r (edge' j i)
  have hfinrank : Module.finrank ℚ (⋀[ℚ]^r W) = Nat.choose (t * r) r := by
    rw [exteriorPower.finrank_eq, Module.finrank_fin_fun]
  have hN' : (t - 1) * Module.finrank ℚ (⋀[ℚ]^r W) < N := by
    rwa [hfinrank]
  have hx : ∀ j : Fin N, φ (x j) ≠ 0 := fun j ↦ by
    rw [wedgeTopMultilinear_edgeVec_ne_zero_iff b hz (hedge'_card j)]
    exact hedge'_disj j
  obtain ⟨idx, y, hidx, hy_range, hy_ne⟩ :=
    exists_distinct_apply_ne_zero_of_finite ht φ x hN' hx
  have hex : ∀ k : Fin t, ∃ i : Fin t, x (idx k) i = y k := fun k ↦ hy_range k
  choose sel hsel using hex
  have hy_eq : y = fun k ↦ edgeVec (R := ℚ) z r (edge' (idx k) (sel k)) := by
    ext1 k
    exact (hsel k).symm
  have hdisj' :
      Pairwise (fun a c ↦ Disjoint (edge' (idx a) (sel a)) (edge' (idx c) (sel c))) := by
    rw [← wedgeTopMultilinear_edgeVec_ne_zero_iff b hz
      (fun k ↦ hedge'_card (idx k) (sel k)), ← hy_eq]
    exact hy_ne
  refine hasRainbowMatching_iff.mpr
    ⟨idx, fun k ↦ edge (idx k) (sel k), hidx, fun k ↦ hedge_mem (idx k) (sel k), ?_⟩
  intro a c hac
  dsimp only
  rw [← htoFin_map (hedge_mem (idx a) (sel a)), ← htoFin_map (hedge_mem (idx c) (sel c)),
    Finset.disjoint_map emb]
  exact hdisj' hac

/-- For `2 ≤ t` and `N > (t - 1) * Nat.choose (t * r) r`, no `r`-uniform hypergraph with `N`
matchings of size `t` avoids a rainbow matching of size `t`. -/
theorem not_avoidsRainbowMatching_of_gt_mul_choose {r t N : ℕ} (ht : 2 ≤ t)
    (hN : (t - 1) * Nat.choose (t * r) r < N) :
    ¬ AvoidsRainbowMatching r t N := by
  intro h
  obtain ⟨_, _, M, hM, hno⟩ := avoidsRainbowMatching_iff.{0}.mp h
  exact hno (exists_rainbowMatching_of_gt_mul_choose ht hM hN)

/-- The avoidance set `{N | AvoidsRainbowMatching r t N}` is bounded above for `2 ≤ t`. -/
theorem bddAbove_avoidsRainbowMatching {r t : ℕ} (ht : 2 ≤ t) :
    BddAbove {N : ℕ | AvoidsRainbowMatching r t N} :=
  bddAbove_avoidsRainbowMatching_of_forall_not fun _ hN ↦
    not_avoidsRainbowMatching_of_gt_mul_choose ht hN

/-- The partite avoidance set `{N | PartiteAvoidsRainbowMatching r t N}` is bounded above for
`2 ≤ t`. -/
theorem bddAbove_partiteAvoidsRainbowMatching {r t : ℕ} (ht : 2 ≤ t) :
    BddAbove {N : ℕ | PartiteAvoidsRainbowMatching r t N} :=
  bddAbove_partiteAvoidsRainbowMatching_of_forall_not fun _ hN hp ↦
    not_avoidsRainbowMatching_of_gt_mul_choose ht hN hp.avoidsRainbowMatching

/-- Unconditional monotonicity `f(r, t) ≤ F(r, t)` for `2 ≤ t`. -/
theorem partiteRainbowMatchingEx_le_rainbowMatchingEx {r t : ℕ} (ht : 2 ≤ t) :
    partiteRainbowMatchingEx r t ≤ rainbowMatchingEx r t :=
  partiteRainbowMatchingEx_le_rainbowMatchingEx_of_bddAbove
    (bddAbove_avoidsRainbowMatching ht)

/-- Correia–Sudakov–Tomon upper bound: for `t ≥ 2` and
any `r` (in particular `r ≥ 2`), `f(r, t) ≤ F(r, t) ≤ (t - 1) * Nat.choose (t * r) r`. -/
theorem rainbowMatchingEx_le_mul_choose {r t : ℕ} (ht : 2 ≤ t) :
    partiteRainbowMatchingEx r t ≤ rainbowMatchingEx r t ∧
      rainbowMatchingEx r t ≤ (t - 1) * Nat.choose (t * r) r :=
  ⟨partiteRainbowMatchingEx_le_rainbowMatchingEx ht,
    rainbowMatchingEx_le_of_forall_not fun _ hN ↦
      not_avoidsRainbowMatching_of_gt_mul_choose ht hN⟩

end UniformUpper

/-! ### `r`-Partite upper bound -/

section PartiteUpper

/-- Any `r`-partite `r`-uniform hypergraph (`2 ≤ t`) with `N > (t - 1) * t ^ r` matchings of size
`t` admits a rainbow matching of size `t`. -/
theorem exists_rainbowMatching_partite_of_gt_mul_pow {r t N : ℕ} {V : Type*}
    (ht : 2 ≤ t) {H : UniformHypergraph r V} (hp : IsPartiteUniform H)
    {M : Fin N → Finset (Finset V)} (hM : ∀ j, IsSizedMatching H t (M j))
    (hN : (t - 1) * t ^ r < N) :
    HasRainbowMatching t M := by
  classical
  obtain ⟨c, hc⟩ := (isPartiteUniform_iff_exists_coloring H).mp hp
  let E : Finset (Finset V) := Finset.univ.biUnion M
  let S : Finset V := E.biUnion id
  let eS : S ≃ Fin S.card := S.equivFin
  let edge : Fin N → Fin t → Finset V := fun j i ↦
    ((M j).equivFinOfCardEq (hM j).card_eq |>.symm i).1
  have hedge_mem : ∀ j i, edge j i ∈ M j := fun j i ↦
    ((M j).equivFinOfCardEq (hM j).card_eq |>.symm i).2
  have hedge_edges : ∀ j i, edge j i ∈ H.edges := fun j i ↦
    (hM j).subset_edges (hedge_mem j i)
  have hedge_inj : ∀ j, Function.Injective (edge j) := fun j i₁ i₂ h ↦
    ((M j).equivFinOfCardEq (hM j).card_eq |>.symm).injective (Subtype.ext h)
  let vert : Fin N → Fin t → Fin r → V := fun j i k ↦
    (hc (edge j i) (hedge_edges j i) k).choose
  have hvert_mem : ∀ j i k, vert j i k ∈ edge j i := fun j i k ↦
    (hc (edge j i) (hedge_edges j i) k).choose_spec.1.1
  have hvert_uniq : ∀ j i k w, w ∈ edge j i → c w = k → w = vert j i k :=
    fun j i k w hw hcw ↦ (hc (edge j i) (hedge_edges j i) k).choose_spec.2 w ⟨hw, hcw⟩
  let vCode : Fin N → Fin t → Fin r → Fin S.card := fun j i k ↦
    eS ⟨vert j i k, mem_biUnion_id_of_mem (hedge_mem j i) (hvert_mem j i k)⟩
  have hvCode_eq : ∀ {j₁ j₂ i₁ i₂ k},
      vCode j₁ i₁ k = vCode j₂ i₂ k → vert j₁ i₁ k = vert j₂ i₂ k := by
    intro j₁ j₂ i₁ i₂ k h
    exact congrArg Subtype.val (eS.injective h)
  let z : Fin r → Fin S.card → (Fin t → ℚ) :=
    fun _ m ↦ vandermondeVec ℚ t m.1
  have hz : ∀ k : Fin r, ∀ f : Fin t → Fin S.card,
      Function.Injective f → LinearIndependent ℚ (z k ∘ f) :=
    fun _ _ hf ↦ linearIndependent_vandermondeVec_fin hf
  let φ : (Fin t → partiteSubspace ℚ r t) →ₘₗ[ℚ] ℚ :=
    partiteWedgeMultilinear ℚ r t
  let x : Fin N → Fin t → partiteSubspace ℚ r t := fun j i ↦
    partiteEdgeVec (R := ℚ) z (vCode j i)
  have hdim_le : Module.finrank ℚ (partiteSubspace ℚ r t) ≤ t ^ r :=
    finrank_partiteSubspace_le ℚ r t
  have hN' : (t - 1) * Module.finrank ℚ (partiteSubspace ℚ r t) < N :=
    lt_of_le_of_lt (Nat.mul_le_mul_left (t - 1) hdim_le) hN
  have hx : ∀ j : Fin N, φ (x j) ≠ 0 := by
    intro j
    rw [partiteWedgeMultilinear_partiteEdgeVec_ne_zero_iff hz]
    intro k i₁ i₂ h
    have hv_eq : vert j i₁ k = vert j i₂ k := hvCode_eq h
    by_contra hne
    have hdisj := (hM j).pairwise_disjoint (hedge_mem j i₁) (hedge_mem j i₂)
      (fun heq ↦ hne (hedge_inj j heq))
    exact Finset.disjoint_left.mp hdisj (hvert_mem j i₁ k) (hv_eq ▸ hvert_mem j i₂ k)
  obtain ⟨idx, y, hidx, hy_range, hy_ne⟩ :=
    exists_distinct_apply_ne_zero_of_finite ht φ x hN' hx
  have hex : ∀ m : Fin t, ∃ i : Fin t, x (idx m) i = y m := fun m ↦ hy_range m
  choose sel hsel using hex
  have hy_eq : y = fun m ↦ partiteEdgeVec (R := ℚ) z (vCode (idx m) (sel m)) := by
    ext1 m
    exact (hsel m).symm
  have hpart_inj : ∀ k : Fin r, Function.Injective (fun m ↦ vCode (idx m) (sel m) k) := by
    rw [← partiteWedgeMultilinear_partiteEdgeVec_ne_zero_iff hz, ← hy_eq]
    exact hy_ne
  refine hasRainbowMatching_iff.mpr
    ⟨idx, fun m ↦ edge (idx m) (sel m), hidx, fun m ↦ hedge_mem (idx m) (sel m), ?_⟩
  intro a b hab
  rw [Finset.disjoint_left]
  intro w hwa hwb
  have hwa_eq : w = vert (idx a) (sel a) (c w) :=
    hvert_uniq (idx a) (sel a) (c w) w hwa rfl
  have hwb_eq : w = vert (idx b) (sel b) (c w) :=
    hvert_uniq (idx b) (sel b) (c w) w hwb rfl
  have hv_eq : vert (idx a) (sel a) (c w) = vert (idx b) (sel b) (c w) :=
    hwa_eq.symm.trans hwb_eq
  have hc_eq : vCode (idx a) (sel a) (c w) = vCode (idx b) (sel b) (c w) := by
    apply eS.symm.injective
    apply Subtype.ext
    simpa [vCode] using hv_eq
  exact hab (hpart_inj (c w) hc_eq)

/-- Partite upper bound: for `t ≥ 2` and any `r` (in particular
`r ≥ 2`), `f(r, t) ≤ (t - 1) * t ^ r`. -/
theorem partiteRainbowMatchingEx_le_mul_pow {r t : ℕ} (ht : 2 ≤ t) :
    partiteRainbowMatchingEx r t ≤ (t - 1) * t ^ r :=
  partiteRainbowMatchingEx_le_of_forall_not fun _ hN h ↦ by
    obtain ⟨_, _, _, hp, hM, hno⟩ := partiteAvoidsRainbowMatching_iff.{0}.mp h
    exact hno (exists_rainbowMatching_partite_of_gt_mul_pow ht hp hM hN)

end PartiteUpper

end Papers.arxiv_2212_07580
