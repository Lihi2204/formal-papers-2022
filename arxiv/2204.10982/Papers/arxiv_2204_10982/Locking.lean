module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Rauh, Pradeep Kr. Banerjee,
   Eckehard Olbrich, Guido Montúfar, and Jürgen Jost, "Continuity and Additivity Properties
   of Information Decompositions", arXiv:2204.10982 (v2), https://arxiv.org/abs/2204.10982.
   Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_10982.BrojaAndDep

/-!
# Non-Locking Properties of Conditional Mutual Information and $I_{\BROJA}$

Formalizes the non-locking bounds from  of `arXiv:2204.10982v2` for
conditional mutual information (`\eqref{eq:SKlockingproperty}`) and the $I_{\BROJA}$ unique
information, together with data-processing monotonicity and
sharp Boolean cryptographic witnesses.

## Main declarations

- **Projections**: `dropSideInfo`, `margSideInfo`, `dropSideInfoMid`, `margSideInfoMid`.
- **CMI non-locking & monotonicity**: `cmiSYZ_ge_dropSideInfo_sub_entropy`,
  `cmiSYZ_dropSideInfo_le_cmiSYZ_add_entropy`, `cmiSZY_dropSideInfo_le`,
  `cmiSZY_ge_dropSideInfoMid_sub_entropy`, `cmiSYZ_dropSideInfoMid_le`.
- **Polytope projection & `UI_BROJA` non-locking**: `dropSideInfo_mem_deltaSet`,
  `margSideInfo_eq_of_mem_deltaSet`, `uIYBROJA_ge_dropSideInfo_sub_entropy`,
  `uIYBROJA_dropSideInfo_le_uIYBROJA_add_entropy`, `sIBROJA_le_dropSideInfo_add_entropy`,
  `uIZBROJA_dropSideInfo_le`, `uIZBROJA_ge_dropSideInfoMid_sub_entropy`,
  `uIYBROJA_dropSideInfoMid_le`.
- **Boolean sharpness witness**: `secretBitLockingDist`, `exists_bool_locking_eq`.

## Source correspondence

- `CAD-PID.tex` (,
  `\eqref{eq:SKlockingproperty}`, ).

## Formalization Notes

- None in this module.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter Set InformationTheory

namespace Papers.arxiv_2204_10982

section SideInformationProjections

variable {S Y Z U : Type*}

/-- Marginalize out the side-information variable `U` from `P : PMF (S × Y × Z × U)`. -/
def dropSideInfo (P : PMF (S × Y × Z × U)) : PMF (S × Y × Z) :=
  P.map fun x ↦ (x.1, x.2.1, x.2.2.1)

lemma dropSideInfo_def (P : PMF (S × Y × Z × U)) :
    dropSideInfo P = P.map fun x ↦ (x.1, x.2.1, x.2.2.1) := (rfl)

/-- Marginal distribution of the side-information variable `U` under `P : PMF (S × Y × Z × U)`. -/
def margSideInfo (P : PMF (S × Y × Z × U)) : PMF U := P.map fun x ↦ x.2.2.2

lemma margSideInfo_def (P : PMF (S × Y × Z × U)) :
    margSideInfo P = P.map fun x ↦ x.2.2.2 := (rfl)

@[simp, grind =] lemma prob_dropSideInfo [Finite S] [Finite Y] [Finite Z] [Fintype U]
    (P : PMF (S × Y × Z × U)) (s : S) (y : Y) (z : Z) :
    prob (dropSideInfo P) (s, y, z) = ∑ u : U, prob P (s, y, z, u) := by
  classical
  let _ := Fintype.ofFinite S; let _ := Fintype.ofFinite Y; let _ := Fintype.ofFinite Z
  rw [dropSideInfo_def, prob_map, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, Prod.mk.injEq, ite_and]; simp

@[simp, grind =] lemma prob_margSideInfo [Fintype S] [Fintype Y] [Fintype Z] [Finite U]
    (P : PMF (S × Y × Z × U)) (u : U) :
    prob (margSideInfo P) u = ∑ s : S, ∑ y : Y, ∑ z : Z, prob P (s, y, z, u) := by
  classical
  let _ := Fintype.ofFinite U
  rw [margSideInfo_def, prob_map, Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]; simp

@[simp] lemma margSY_dropSideInfo (P : PMF (S × Y × Z × U)) :
    margSY (dropSideInfo P) = margSY P := by
  rw [margSY_def, dropSideInfo_def, margSY_def, PMF.map_comp]; rfl

@[simp] lemma margSZ_dropSideInfo (P : PMF (S × Y × Z × U)) :
    margSZ (dropSideInfo P) = (margSZ P).map fun x ↦ (x.1, x.2.1) := by
  rw [margSZ_def, dropSideInfo_def, margSZ_def, PMF.map_comp, PMF.map_comp]; rfl

@[simp] lemma margS_dropSideInfo (P : PMF (S × Y × Z × U)) :
    margS (dropSideInfo P) = margS P := by
  rw [margS_def, dropSideInfo_def, margS_def, PMF.map_comp]; rfl

lemma margSideInfo_eq_margSZ_map (P : PMF (S × Y × Z × U)) :
    margSideInfo P = (margSZ P).map fun x ↦ x.2.2 := by
  rw [margSideInfo_def, margSZ_def, PMF.map_comp]; rfl

@[simp] lemma miSY_dropSideInfo [Fintype S] [Fintype Y] (P : PMF (S × Y × Z × U)) :
    miSY (dropSideInfo P) = miSY P := by rw [miSY_def, margSY_dropSideInfo, miSY_def]

/-- Marginalize out side information `U` attached to `Y` in `(S, (Y, U), Z)`. -/
def dropSideInfoMid (P : PMF (S × (Y × U) × Z)) : PMF (S × Y × Z) :=
  P.map fun x ↦ (x.1, x.2.1.1, x.2.2)

lemma dropSideInfoMid_def (P : PMF (S × (Y × U) × Z)) :
    dropSideInfoMid P = P.map fun x ↦ (x.1, x.2.1.1, x.2.2) := (rfl)

/-- Marginal distribution of side information `U` in `P : PMF (S × (Y × U) × Z)`. -/
def margSideInfoMid (P : PMF (S × (Y × U) × Z)) : PMF U := P.map fun x ↦ x.2.1.2

lemma margSideInfoMid_def (P : PMF (S × (Y × U) × Z)) :
    margSideInfoMid P = P.map fun x ↦ x.2.1.2 := (rfl)

@[simp] lemma dropSideInfo_swapYZ (P : PMF (S × (Y × U) × Z)) :
    dropSideInfo (swapYZ P) = swapYZ (dropSideInfoMid P) := by
  rw [dropSideInfo_def, swapYZ_def, dropSideInfoMid_def, swapYZ_def, PMF.map_comp, PMF.map_comp]
  rfl

@[simp] lemma margSideInfo_swapYZ (P : PMF (S × (Y × U) × Z)) :
    margSideInfo (swapYZ P) = margSideInfoMid P := by
  rw [margSideInfo_def, swapYZ_def, margSideInfoMid_def, PMF.map_comp]; rfl

end SideInformationProjections

section CMINonLocking

private lemma condEntropyRVReal_pmf_map {Ω γ α β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace γ] [MeasurableSpace α] [MeasurableSpace β]
    [Fintype α] [Fintype β] (P : PMF Ω) {g : Ω → γ} (hg : Measurable g)
    (U' : γ → α) (V' : γ → β) (hU' : Measurable U') (hV' : Measurable V') :
    condEntropyRVReal U' V' (P.map g).toMeasure =
      condEntropyRVReal (U' ∘ g) (V' ∘ g) P.toMeasure := by
  rw [condEntropyRVReal_def, ← PMF.toMeasure_map g P hg, Measure.map_map (hU'.prodMk hV') hg]; rfl

private lemma cmiSYZ_pmf_map {Ω S Y Z : Type*} [Fintype S] [Fintype Y] [Fintype Z]
    [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (P : PMF Ω) {g : Ω → S × Y × Z} (hg : Measurable g) :
    cmiSYZ (P.map g) =
      condEntropyRVReal (fun ω ↦ (g ω).1) (fun ω ↦ (g ω).2.2) P.toMeasure -
        condEntropyRVReal (fun ω ↦ (g ω).1) (fun ω ↦ ((g ω).2.1, (g ω).2.2)) P.toMeasure := by
  rw [cmiSYZ_def, condMutualInfo_eq_condMutualInfoRVReal,
    condMutualInfoRVReal_eq_cond_sub (U := (Prod.fst : S × Y × Z → S))
      (V := fun x : S × Y × Z ↦ x.2.1) (W := fun x : S × Y × Z ↦ x.2.2)
      measurable_fst.aemeasurable (measurable_fst.comp measurable_snd).aemeasurable
      (measurable_snd.comp measurable_snd).aemeasurable,
    condEntropyRVReal_pmf_map P hg Prod.fst (fun x : S × Y × Z ↦ x.2.2) measurable_fst
      (measurable_snd.comp measurable_snd),
    condEntropyRVReal_pmf_map P hg Prod.fst (fun x : S × Y × Z ↦ (x.2.1, x.2.2)) measurable_fst
      ((measurable_fst.comp measurable_snd).prodMk (measurable_snd.comp measurable_snd))]
  rfl

private lemma cmiSYZ_ge_dropSideInfo_sub_entropy_aux {S Y Z U : Type*}
    [Fintype S] [Fintype Y] [Fintype Z] [Fintype U]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [MeasurableSpace Z] [MeasurableSingletonClass Z]
    [MeasurableSpace U] [MeasurableSingletonClass U]
    (P : PMF (S × Y × Z × U)) :
    cmiSYZ (dropSideInfo P) - entropy (margSideInfo P) ≤ cmiSYZ P := by
  let fS : S × Y × Z × U → S := fun x ↦ x.1; let fY : S × Y × Z × U → Y := fun x ↦ x.2.1
  let fZ : S × Y × Z × U → Z := fun x ↦ x.2.2.1; let fU : S × Y × Z × U → U := fun x ↦ x.2.2.2
  have hfS : Measurable fS := measurable_fst
  have hfY : Measurable fY := measurable_fst.comp measurable_snd
  have hfZ : Measurable fZ := measurable_fst.comp (measurable_snd.comp measurable_snd)
  have hfU : Measurable fU := measurable_snd.comp (measurable_snd.comp measurable_snd)
  have hdrop := cmiSYZ_pmf_map P (g := fun x : S × Y × Z × U ↦ (x.1, x.2.1, x.2.2.1))
    (hfS.prodMk (hfY.prodMk hfZ))
  have hfull := cmiSYZ_pmf_map P (g := id) measurable_id; rw [PMF.map_id] at hfull
  have hdata : condEntropyRVReal fS (fun x ↦ (fY x, (fZ x, fU x))) P.toMeasure ≤
      condEntropyRVReal fS (fun x ↦ (fY x, fZ x)) P.toMeasure :=
    condEntropyRVReal_le_comp_right (h := fun p : Y × Z × U ↦ (p.1, p.2.1))
      hfS.aemeasurable (hfY.prodMk (hfZ.prodMk hfU)).aemeasurable
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hswap : condEntropyRVReal fS (fun x ↦ (fZ x, fU x)) P.toMeasure =
      condEntropyRVReal fS (fun x ↦ (fU x, fZ x)) P.toMeasure :=
    (condEntropyRVReal_comp_equiv_right (MeasurableEquiv.prodComm : Z × U ≃ᵐ U × Z)
      hfS.aemeasurable (hfZ.prodMk hfU).aemeasurable).symm
  have hcmi_sub : condEntropyRVReal fS fZ P.toMeasure -
      condEntropyRVReal fS (fun x ↦ (fZ x, fU x)) P.toMeasure =
      condMutualInfoRVReal fU fS fZ P.toMeasure := by
    rw [hswap, ← condMutualInfoRVReal_eq_cond_sub hfS.aemeasurable hfU.aemeasurable
      hfZ.aemeasurable, condMutualInfoRVReal_comm hfS.aemeasurable hfU.aemeasurable
      hfZ.aemeasurable]
  have hcmi_eq := condMutualInfoRVReal_eq_cond_sub (P := P.toMeasure)
    hfU.aemeasurable hfS.aemeasurable hfZ.aemeasurable
  have hent_le := condEntropyRVReal_le_shannonEntropyRVReal (P := P.toMeasure)
    hfU.aemeasurable hfZ.aemeasurable
  have hent_eq : entropy (margSideInfo P) = shannonEntropyRVReal fU P.toMeasure := by
    rw [shannonEntropyRVReal_def, PMF.toMeasure_map _ P hfU, shannonEntropyReal_toMeasure,
      ← margSideInfo_def]; rfl
  change cmiSYZ (dropSideInfo P) = condEntropyRVReal fS fZ P.toMeasure -
    condEntropyRVReal fS (fun x ↦ (fY x, fZ x)) P.toMeasure at hdrop
  change cmiSYZ P = condEntropyRVReal fS (fun x ↦ (fZ x, fU x)) P.toMeasure -
    condEntropyRVReal fS (fun x ↦ (fY x, (fZ x, fU x))) P.toMeasure at hfull
  linarith [condEntropyRVReal_nonneg fU (fun x ↦ (fS x, fZ x)) P.toMeasure]

/-- **Non-locking property of conditional mutual information**: revealing side information `U`
to `Z` reduces `I(S; Y | Z)` by at most `H(U)`. -/
theorem cmiSYZ_ge_dropSideInfo_sub_entropy {S Y Z U : Type*}
    [Fintype S] [Fintype Y] [Fintype Z] [Fintype U] (P : PMF (S × Y × Z × U)) :
    cmiSYZ (dropSideInfo P) - entropy (margSideInfo P) ≤ cmiSYZ P := by
  let _ : MeasurableSpace S := ⊤; let _ : MeasurableSpace Y := ⊤
  let _ : MeasurableSpace Z := ⊤; let _ : MeasurableSpace U := ⊤
  exact cmiSYZ_ge_dropSideInfo_sub_entropy_aux P

/-- Additive rearrangement of the conditional mutual information non-locking bound. -/
theorem cmiSYZ_dropSideInfo_le_cmiSYZ_add_entropy {S Y Z U : Type*}
    [Fintype S] [Fintype Y] [Fintype Z] [Fintype U] (P : PMF (S × Y × Z × U)) :
    cmiSYZ (dropSideInfo P) ≤ cmiSYZ P + entropy (margSideInfo P) :=
  sub_le_iff_le_add.1 (cmiSYZ_ge_dropSideInfo_sub_entropy P)

private lemma cmiSZY_dropSideInfo_le_aux {S Y Z U : Type*}
    [Fintype S] [Fintype Y] [Fintype Z] [Fintype U]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [MeasurableSpace Z] [MeasurableSingletonClass Z]
    [MeasurableSpace U] [MeasurableSingletonClass U]
    (P : PMF (S × Y × Z × U)) :
    cmiSZY (dropSideInfo P) ≤ cmiSZY P := by
  let fS : S × Y × Z × U → S := fun x ↦ x.1; let fY : S × Y × Z × U → Y := fun x ↦ x.2.1
  let fZ : S × Y × Z × U → Z := fun x ↦ x.2.2.1; let fU : S × Y × Z × U → U := fun x ↦ x.2.2.2
  have hfS : Measurable fS := measurable_fst
  have hfY : Measurable fY := measurable_fst.comp measurable_snd
  have hfZ : Measurable fZ := measurable_fst.comp (measurable_snd.comp measurable_snd)
  have hfU : Measurable fU := measurable_snd.comp (measurable_snd.comp measurable_snd)
  have hdrop_eq : swapYZ (dropSideInfo P) = P.map (fun x ↦ (x.1, x.2.2.1, x.2.1)) := by
    rw [swapYZ_def, dropSideInfo_def, PMF.map_comp]; rfl
  have h1 := cmiSYZ_pmf_map P (g := fun x : S × Y × Z × U ↦ (x.1, x.2.2.1, x.2.1))
    (hfS.prodMk (hfZ.prodMk hfY))
  have h2 := cmiSYZ_pmf_map P (g := fun x : S × Y × Z × U ↦ (x.1, (x.2.2.1, x.2.2.2), x.2.1))
    (hfS.prodMk ((hfZ.prodMk hfU).prodMk hfY))
  rw [← hdrop_eq, cmiSYZ_swapYZ] at h1
  change cmiSZY P = condEntropyRVReal fS fY P.toMeasure -
    condEntropyRVReal fS (fun x ↦ ((fZ x, fU x), fY x)) P.toMeasure at h2
  have hdata : condEntropyRVReal fS (fun x ↦ ((fZ x, fU x), fY x)) P.toMeasure ≤
      condEntropyRVReal fS (fun x ↦ (fZ x, fY x)) P.toMeasure :=
    condEntropyRVReal_le_comp_right (h := fun p : (Z × U) × Y ↦ (p.1.1, p.2))
      hfS.aemeasurable ((hfZ.prodMk hfU).prodMk hfY).aemeasurable
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  linarith

/-- Monotonicity of `I(S; Z | Y)` under adjoining side information `U` to `Z`. -/
theorem cmiSZY_dropSideInfo_le {S Y Z U : Type*}
    [Fintype S] [Fintype Y] [Fintype Z] [Fintype U] (P : PMF (S × Y × Z × U)) :
    cmiSZY (dropSideInfo P) ≤ cmiSZY P := by
  let _ : MeasurableSpace S := ⊤; let _ : MeasurableSpace Y := ⊤
  let _ : MeasurableSpace Z := ⊤; let _ : MeasurableSpace U := ⊤
  exact cmiSZY_dropSideInfo_le_aux P

/-- Symmetric conditional mutual information non-locking when side information `U` is given to
`Y`. -/
theorem cmiSZY_ge_dropSideInfoMid_sub_entropy {S Y Z U : Type*}
    [Fintype S] [Fintype Y] [Fintype Z] [Fintype U] (P : PMF (S × (Y × U) × Z)) :
    cmiSZY (dropSideInfoMid P) - entropy (margSideInfoMid P) ≤ cmiSZY P := by
  simpa [cmiSYZ_swapYZ] using cmiSYZ_ge_dropSideInfo_sub_entropy (swapYZ P)

/-- Monotonicity of `I(S; Y | Z)` under adjoining side information `U` to `Y`. -/
theorem cmiSYZ_dropSideInfoMid_le {S Y Z U : Type*}
    [Fintype S] [Fintype Y] [Fintype Z] [Fintype U] (P : PMF (S × (Y × U) × Z)) :
    cmiSYZ (dropSideInfoMid P) ≤ cmiSYZ P := by
  simpa [cmiSYZ_swapYZ] using cmiSZY_dropSideInfo_le (swapYZ P)

end CMINonLocking

section BROJANonLocking

variable {S Y Z U : Type*}

/-- Dropping side information `U` projects the marginal polytope `Δ_P` into
`Δ_{dropSideInfo P}`. -/
lemma dropSideInfo_mem_deltaSet {P Q : PMF (S × Y × Z × U)} (hQ : Q ∈ deltaSet P) :
    dropSideInfo Q ∈ deltaSet (dropSideInfo P) :=
  ⟨by rw [margSY_dropSideInfo, margSY_dropSideInfo, hQ.1],
   by rw [margSZ_dropSideInfo, margSZ_dropSideInfo, hQ.2]⟩

/-- Every distribution in `Δ_P` preserves the side-information marginal `P_U`. -/
lemma margSideInfo_eq_of_mem_deltaSet {P Q : PMF (S × Y × Z × U)} (hQ : Q ∈ deltaSet P) :
    margSideInfo Q = margSideInfo P := by
  rw [margSideInfo_eq_margSZ_map, margSideInfo_eq_margSZ_map, hQ.2]

variable [Fintype S] [Fintype Y] [Fintype Z] [Fintype U]

/-- **Non-locking property of `UI_BROJA`**: giving side information `U` to `Z` decreases
`UI_BROJA(S; Y \ Z)` by at most `H(U)`. -/
theorem uIYBROJA_ge_dropSideInfo_sub_entropy (P : PMF (S × Y × Z × U)) :
    uIYBROJA (dropSideInfo P) - entropy (margSideInfo P) ≤ uIYBROJA P := by
  obtain ⟨Q, hQmem, hQeq⟩ := exists_isMin_uIYBROJA P
  have hdrop : uIYBROJA (dropSideInfo P) ≤ cmiSYZ (dropSideInfo Q) :=
    uIYBROJA_le_cmiSYZ_of_mem (dropSideInfo_mem_deltaSet hQmem)
  have hcmi := cmiSYZ_ge_dropSideInfo_sub_entropy Q
  rw [margSideInfo_eq_of_mem_deltaSet hQmem] at hcmi
  linarith

/-- Additive rearrangement of the `UI_BROJA` non-locking inequality. -/
theorem uIYBROJA_dropSideInfo_le_uIYBROJA_add_entropy (P : PMF (S × Y × Z × U)) :
    uIYBROJA (dropSideInfo P) ≤ uIYBROJA P + entropy (margSideInfo P) :=
  sub_le_iff_le_add.1 (uIYBROJA_ge_dropSideInfo_sub_entropy P)

/-- Revealing side information `U` to `Z` increases `SI_BROJA` by at most `H(U)`. -/
theorem sIBROJA_le_dropSideInfo_add_entropy (P : PMF (S × Y × Z × U)) :
    sIBROJA P ≤ sIBROJA (dropSideInfo P) + entropy (margSideInfo P) := by
  rw [sIBROJA_def, sIBROJA_def, miSY_dropSideInfo]
  linarith [uIYBROJA_ge_dropSideInfo_sub_entropy P]

/-- **Monotonicity of `UI_BROJA(S; Z \ Y)`**: giving extra side information `U` to `Z` cannot
decrease `UI_BROJA(S; Z \ Y)`. -/
theorem uIZBROJA_dropSideInfo_le (P : PMF (S × Y × Z × U)) :
    uIZBROJA (dropSideInfo P) ≤ uIZBROJA P := by
  obtain ⟨Q', hQ'mem, hQ'eq⟩ := exists_isMin_uIYBROJA (swapYZ P)
  let Q : PMF (S × Y × Z × U) := swapYZ Q'
  have hQmem : Q ∈ deltaSet P := swapYZ_mem_deltaSet_iff.1 (by simpa [Q] using hQ'mem)
  have hle : uIZBROJA (dropSideInfo P) ≤ cmiSZY (dropSideInfo Q) := by
    rw [uIZBROJA_def, ← cmiSYZ_swapYZ]
    exact uIYBROJA_le_cmiSYZ_of_mem (swapYZ_mem_deltaSet_iff.2 (dropSideInfo_mem_deltaSet hQmem))
  have hcmiQ : cmiSZY Q = uIZBROJA P := by
    rw [← cmiSYZ_swapYZ, show swapYZ Q = Q' from swapYZ_swapYZ Q', hQ'eq, uIZBROJA_def]
  linarith [cmiSZY_dropSideInfo_le Q]

/-- Symmetric `UI_BROJA` non-locking: giving side information `U` to `Y` decreases
`UI_BROJA(S; Z \ Y)` by at most `H(U)`. -/
theorem uIZBROJA_ge_dropSideInfoMid_sub_entropy (P : PMF (S × (Y × U) × Z)) :
    uIZBROJA (dropSideInfoMid P) - entropy (margSideInfoMid P) ≤ uIZBROJA P := by
  simpa [uIYBROJA_swapYZ] using uIYBROJA_ge_dropSideInfo_sub_entropy (swapYZ P)

/-- Monotonicity of `UI_BROJA(S; Y \ Z)` when extra side information `U` is given to `Y`. -/
theorem uIYBROJA_dropSideInfoMid_le (P : PMF (S × (Y × U) × Z)) :
    uIYBROJA (dropSideInfoMid P) ≤ uIYBROJA P := by
  simpa [uIYBROJA_swapYZ] using uIZBROJA_dropSideInfo_le (swapYZ P)

end BROJANonLocking

section NonVacuityWitnesses

lemma cmiSYZ_eq_entropy {S Y Z : Type*} [Fintype S] [Fintype Y] [Fintype Z]
    (P : PMF (S × Y × Z)) :
    cmiSYZ P = entropy (margSZ P) + entropy (margYZ P) - entropy P - entropy (margZ P) := by
  have h1 := miSYZ_eq_miSZ_add_cmiSYZ P
  rw [miSYZ_def, miSZ_def, mutualInfo_def, mutualInfo_def, margSZ_fst, margSZ_snd,
    show P.map Prod.fst = margS P from rfl, show P.map Prod.snd = margYZ P from rfl] at h1
  linarith

private lemma entropy_eq_log_two_of_pair {α : Type*} [Fintype α]
    (p : PMF α) (a b : α) (hab : a ≠ b) (ha : prob p a = 1 / 2) (hb : prob p b = 1 / 2) :
    entropy p = Real.log 2 := by
  classical
  have hzero : ∀ x, x ≠ a → x ≠ b → prob p x = 0 := by
    have hsum := sum_prob_eq_one p
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hab.symm, Finset.mem_univ b⟩),
      ha, hb] at hsum
    have hs0 : ∑ x ∈ (Finset.univ.erase a).erase b, prob p x = 0 := by linarith
    intro x hxa hxb
    exact (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ prob_nonneg p _).1 hs0 x
      (Finset.mem_erase.2 ⟨hxb, Finset.mem_erase.2 ⟨hxa, Finset.mem_univ x⟩⟩)
  rw [entropy_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ a),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hab.symm, Finset.mem_univ b⟩),
    Finset.sum_eq_zero fun x hx ↦ by
      have hx' := Finset.mem_erase.1 hx
      rw [hzero x (Finset.mem_erase.1 hx'.2).1 hx'.1, Real.negMulLog_zero],
    ha, hb, Real.negMulLog, show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
  ring

private lemma uIYBROJA_eq_cmiSYZ_of_eq_zero_of_ne {W : Type*} [Fintype W]
    {P : PMF (Bool × Bool × W)} (hdiag : ∀ s y : Bool, s ≠ y → prob (margSY P) (s, y) = 0) :
    uIYBROJA P = cmiSYZ P := by
  obtain ⟨Q, hQmem, hQeq⟩ := exists_isMin_uIYBROJA P
  have hQP : Q = P := by
    refine pmf_ext_prob fun ⟨s, y, w⟩ ↦ ?_
    have hoff : ∀ R : PMF (Bool × Bool × W),
        (∀ a b : Bool, a ≠ b → prob (margSY R) (a, b) = 0) →
        ∀ a b : Bool, a ≠ b → prob R (a, b, w) = 0 := fun R hR a b hab ↦
      le_antisymm ((Finset.single_le_sum (fun w' _ ↦ prob_nonneg R (a, b, w'))
        (Finset.mem_univ w)).trans_eq (by rw [← prob_margSY]; exact hR a b hab))
        (prob_nonneg R _)
    have hQdiag : ∀ a b : Bool, a ≠ b → prob (margSY Q) (a, b) = 0 := fun a b hab ↦ by
      rw [hQmem.1]; exact hdiag a b hab
    by_cases hsy : s = y
    · subst hsy
      have hsum : ∀ R : PMF (Bool × Bool × W),
          prob (margSZ R) (s, w) = prob R (s, s, w) + prob R (s, !s, w) := fun R ↦ by
        rw [prob_margSZ, Fintype.sum_bool]; cases s <;> simp [add_comm]
      have hQ0 := hoff Q hQdiag s (!s) (by cases s <;> decide)
      have hP0 := hoff P hdiag s (!s) (by cases s <;> decide)
      linarith [hsum Q, hsum P, show prob (margSZ Q) (s, w) = prob (margSZ P) (s, w) from
        by rw [hQmem.2]]
    · rw [hoff Q hQdiag s y hsy, hoff P hdiag s y hsy]
  rw [← hQeq, hQP]

/-- Secret-bit cryptographic witness `S = Y = U` uniform on `Bool` with `Z = false`:
without `U`, `UI_BROJA(S; Y \ Z) = log 2`, and revealing `U` to `Z` unlocks it to `0`. -/
def secretBitLockingDist : PMF (Bool × Bool × Bool × Bool) :=
  pmfOfReal
    (fun x : Bool × Bool × Bool × Bool ↦
      if x.1 = x.2.1 ∧ x.2.2.1 = false ∧ x.2.2.2 = x.1 then (1 / 2 : ℝ) else 0)
    (fun x ↦ by split_ifs <;> norm_num)
    (by simp only [Fintype.sum_prod_type, Fintype.sum_bool]; norm_num)

@[simp, grind =] lemma prob_secretBitLockingDist (s y z u : Bool) :
    prob secretBitLockingDist (s, y, z, u) =
      if s = y ∧ z = false ∧ u = s then (1 / 2 : ℝ) else 0 :=
  prob_pmfOfReal _ _ _ (s, y, z, u)

/-- Sharpness and strict positivity witness for the non-locking bounds of `cmiSYZ` and
`uIYBROJA` on `Bool × Bool × Bool × Bool`. -/
theorem exists_bool_locking_eq :
    ∃ P : PMF (Bool × Bool × Bool × Bool),
      0 < entropy (margSideInfo P) ∧ 0 < uIYBROJA (dropSideInfo P) ∧
      cmiSYZ (dropSideInfo P) - entropy (margSideInfo P) = cmiSYZ P ∧
      uIYBROJA (dropSideInfo P) - entropy (margSideInfo P) = uIYBROJA P := by
  let P := secretBitLockingDist
  have hU : entropy (margSideInfo P) = Real.log 2 :=
    entropy_eq_log_two_of_pair _ false true (by decide) (by simp [P]) (by simp [P])
  have hdrop_cmi : cmiSYZ (dropSideInfo P) = Real.log 2 := by
    have hSZ : entropy (margSZ (dropSideInfo P)) = Real.log 2 :=
      entropy_eq_log_two_of_pair _ (false, false) (true, false) (by decide)
        (by rw [prob_margSZ]; simp [P]) (by rw [prob_margSZ]; simp [P])
    have hYZ : entropy (margYZ (dropSideInfo P)) = Real.log 2 :=
      entropy_eq_log_two_of_pair _ (false, false) (true, false) (by decide)
        (by rw [prob_margYZ]; simp [P]) (by rw [prob_margYZ]; simp [P])
    have hJ : entropy (dropSideInfo P) = Real.log 2 :=
      entropy_eq_log_two_of_pair _ (false, false, false) (true, true, false) (by decide)
        (by simp [P]) (by simp [P])
    have hZ : entropy (margZ (dropSideInfo P)) = 0 := by
      rw [entropy_def, Fintype.sum_bool]; simp [prob_margZ, prob_dropSideInfo, P]; norm_num
    rw [cmiSYZ_eq_entropy, hSZ, hYZ, hJ, hZ]; ring
  have hdrop_ui : uIYBROJA (dropSideInfo P) = Real.log 2 := by
    rw [uIYBROJA_eq_cmiSYZ_of_eq_zero_of_ne, hdrop_cmi]
    intro s y hsy; rw [prob_margSY, Fintype.sum_bool]
    cases s <;> cases y <;> simp_all [prob_dropSideInfo, P]
  have hfull_cmi : cmiSYZ P = 0 := (cmiSYZ_eq_zero_iff P).2 fun s y ⟨z, u⟩ ↦ by
    cases s <;> cases y <;> cases z <;> cases u <;> simp [prob_margZ, prob_margSZ, prob_margYZ, P]
  have hfull_ui : uIYBROJA P = 0 :=
    le_antisymm ((uIYBROJA_le_cmiSYZ P).trans_eq hfull_cmi) (uIYBROJA_nonneg P)
  refine ⟨P, by rw [hU]; exact Real.log_pos (by norm_num),
    by rw [hdrop_ui]; exact Real.log_pos (by norm_num),
    by rw [hdrop_cmi, hU, hfull_cmi, sub_self],
    by rw [hdrop_ui, hU, hfull_ui, sub_self]⟩

end NonVacuityWitnesses

end Papers.arxiv_2204_10982
