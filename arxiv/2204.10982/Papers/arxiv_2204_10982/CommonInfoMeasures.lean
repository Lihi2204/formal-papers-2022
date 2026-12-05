module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Rauh, Pradeep Kr. Banerjee,
   Eckehard Olbrich, Guido Montúfar, and Jürgen Jost, "Continuity and Additivity Properties
   of Information Decompositions", arXiv:2204.10982 (v1), https://arxiv.org/abs/2204.10982.
   Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_10982.Framework

/-!
# Common-Information Bivariate Decompositions: $I_\cap^\wedge$ and $I_\cap^{\mathrm{GH}}$

Formalizes the deterministic common-randomness ($I_\cap^\wedge$, `\eqref{eq:def-wedge}`) and
Griffith–Ho ($I_\cap^{\mathrm{GH}}$, `\eqref{eq:def-GH}`) shared-information bivariate
decompositions from Section 2 of `arXiv:2204.10982v1`, together with
the inequality $SI_\cap^\wedge \le SI_\cap^{\mathrm{GH}}$.

## Main declarations

- **Deterministic common randomness $I_\cap^\wedge$ (`\eqref{eq:def-wedge}`)**:
  `IsCommonDeterministic`, `sICapWedge`, `uIYCapWedge`, `uIZCapWedge`, `cICapWedge`, `pidCapWedge`,
  `isBivariatePID_capWedge`, `sICapWedge_nonneg`.
- **Griffith–Ho common information $I_\cap^{\mathrm{GH}}$ (`\eqref{eq:def-GH}`)**: `IsCommonGH`,
  `sICapGH`, `uIYCapGH`, `uIZCapGH`, `cICapGH`, `pidCapGH`, `isBivariatePID_capGH`,
  `sICapGH_nonneg`, `sICapWedge_le_sICapGH`.

## Source correspondence

- `CAD-PID.tex` (Section 2 ,
  `\eqref{eq:def-wedge}` and `\eqref{eq:def-GH}`).

## Formalization Notes

- None in this module.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter Set InformationTheory

namespace Papers.arxiv_2204_10982

section CommonDeterministic

/-- Predicate `Q = f(Y) = f'(Z)` `P`-almost surely. -/
def IsCommonDeterministic {S Y Z Q : Type*} (P : PMF (S × Y × Z))
    (f : Y → Q) (f' : Z → Q) : Prop :=
  ∀ s y z, 0 < prob P (s, y, z) → f y = f' z

lemma IsCommonDeterministic.swapYZ {S Y Z Q : Type*} {P : PMF (S × Y × Z)}
    {f : Y → Q} {f' : Z → Q} (h : IsCommonDeterministic P f f') :
    IsCommonDeterministic (Papers.arxiv_2204_10982.swapYZ P) f' f := by
  intro s z y hp
  rw [prob_swapYZ_general] at hp
  exact (h s y z hp).symm
where
  prob_swapYZ_general (P : PMF (S × Y × Z)) (s : S) (z : Z) (y : Y) :
      prob (Papers.arxiv_2204_10982.swapYZ P) (s, z, y) = prob P (s, y, z) := by
    classical
    rw [prob_def, prob_def, swapYZ_def, PMF.map_apply,
      tsum_eq_single (s, y, z) fun x hx ↦ by
        simp only [Prod.mk.injEq]
        rw [ite_eq_right]
        rintro ⟨rfl, rfl, rfl⟩
        exact hx rfl]
    simp

lemma pmf_map_eq_of_eq_on_pos {α β : Type*} [Finite α] (p : PMF α) {g₁ g₂ : α → β}
    (hg : ∀ x, 0 < prob p x → g₁ x = g₂ x) : p.map g₁ = p.map g₂ := by
  classical
  let _ := Fintype.ofFinite α
  refine pmf_ext_prob fun b ↦ ?_
  rw [prob_map, prob_map]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : prob p x = 0
  · simp [hx]
  · rw [hg x (lt_of_le_of_ne (prob_nonneg p x) (Ne.symm hx))]

/-- Deterministic common shared information `SI_∩^∧(S; Y, Z)`. -/
def sICapWedge {S Y Z : Type*} [Fintype S] (P : PMF (S × Y × Z)) : ℝ :=
  sSup { r : ℝ | ∃ (Q : Type) (_ : Fintype Q) (f : Y → Q) (f' : Z → Q),
    IsCommonDeterministic P f f' ∧ r = mutualInfo (P.map fun x : S × Y × Z ↦ (x.1, f x.2.1)) }

lemma sICapWedge_def {S Y Z : Type*} [Fintype S] (P : PMF (S × Y × Z)) :
    sICapWedge P = sSup { r : ℝ | ∃ (Q : Type) (_ : Fintype Q) (f : Y → Q) (f' : Z → Q),
      IsCommonDeterministic P f f' ∧
      r = mutualInfo (P.map fun x : S × Y × Z ↦ (x.1, f x.2.1)) } := rfl

private lemma mutualInfo_commonDeterministic_le_miSY {S Y Z Q : Type*}
    [Fintype S] [Fintype Y] [Fintype Q] (P : PMF (S × Y × Z)) (f : Y → Q) :
    mutualInfo (P.map fun x : S × Y × Z ↦ (x.1, f x.2.1)) ≤ miSY P := by
  have hmap : P.map (fun x : S × Y × Z ↦ (x.1, f x.2.1)) =
      (margSY P).map (Prod.map id f) := by
    rw [margSY, PMF.map_comp]
    rfl
  rw [hmap, miSY_def]
  exact mutualInfo_map_le (margSY P) id f

private lemma mutualInfo_commonDeterministic_le_miSZ {S Y Z Q : Type*}
    [Fintype S] [Finite Y] [Fintype Z] [Fintype Q]
    (P : PMF (S × Y × Z)) {f : Y → Q} {f' : Z → Q} (h : IsCommonDeterministic P f f') :
    mutualInfo (P.map fun x : S × Y × Z ↦ (x.1, f x.2.1)) ≤ miSZ P := by
  have h1 : P.map (fun x : S × Y × Z ↦ (x.1, f x.2.1)) =
      P.map (fun x : S × Y × Z ↦ (x.1, f' x.2.2)) :=
    pmf_map_eq_of_eq_on_pos P fun ⟨s, y, z⟩ hp ↦ congrArg (s, ·) (h s y z hp)
  have h2 : P.map (fun x : S × Y × Z ↦ (x.1, f' x.2.2)) =
      (margSZ P).map (Prod.map id f') := by
    rw [margSZ, PMF.map_comp]
    rfl
  rw [h1, h2, miSZ_def]
  exact mutualInfo_map_le (margSZ P) id f'

lemma bddAbove_sICapWedge {S Y Z : Type*} [Fintype S] [Finite Y] [Finite Z]
    (P : PMF (S × Y × Z)) :
    BddAbove { r : ℝ | ∃ (Q : Type) (_ : Fintype Q) (f : Y → Q) (f' : Z → Q),
      IsCommonDeterministic P f f' ∧
      r = mutualInfo (P.map fun x : S × Y × Z ↦ (x.1, f x.2.1)) } := by
  let _ := Fintype.ofFinite Y
  let _ := Fintype.ofFinite Z
  exact ⟨min (miSY P) (miSZ P), by
    rintro _ ⟨Q, _, f, f', hdet, rfl⟩
    exact le_min (mutualInfo_commonDeterministic_le_miSY P f)
      (mutualInfo_commonDeterministic_le_miSZ P hdet)⟩

lemma zero_mem_sICapWedge_set {S Y Z : Type*} [Fintype S] (P : PMF (S × Y × Z)) :
    (0 : ℝ) ∈ { r : ℝ | ∃ (Q : Type) (_ : Fintype Q) (f : Y → Q) (f' : Z → Q),
      IsCommonDeterministic P f f' ∧
      r = mutualInfo (P.map fun x : S × Y × Z ↦ (x.1, f x.2.1)) } := by
  refine ⟨Unit, inferInstance, fun _ ↦ (), fun _ ↦ (), fun _ _ _ _ ↦ rfl, ?_⟩
  have hle := mutualInfo_le_min_log_card (P.map fun x : S × Y × Z ↦ (x.1, ()))
  have hge := mutualInfo_nonneg (P.map fun x : S × Y × Z ↦ (x.1, ()))
  have hlog0 : Real.log (min (Fintype.card S : ℝ) (Fintype.card Unit : ℝ)) = 0 := by
    rcases Nat.eq_zero_or_pos (Fintype.card S) with hS | hS
    · simp [hS]
    · have h1 : (1 : ℝ) ≤ Fintype.card S := by exact_mod_cast hS
      simp [min_eq_right h1]
  rw [hlog0] at hle
  exact (le_antisymm hle hge).symm

lemma sICapWedge_nonneg {S Y Z : Type*} [Fintype S] [Finite Y] [Finite Z]
    (P : PMF (S × Y × Z)) : 0 ≤ sICapWedge P :=
  le_csSup (bddAbove_sICapWedge P) (zero_mem_sICapWedge_set P)

private lemma sICapWedge_le_swapYZ {S Y Z : Type*} [Fintype S] [Finite Y] [Finite Z]
    (P : PMF (S × Y × Z)) : sICapWedge P ≤ sICapWedge (swapYZ P) := by
  refine csSup_le ⟨0, zero_mem_sICapWedge_set P⟩ ?_
  rintro _ ⟨Q, _, f, f', hdet, rfl⟩
  refine le_csSup (bddAbove_sICapWedge (swapYZ P))
    ⟨Q, inferInstance, f', f, hdet.swapYZ, ?_⟩
  have hmap : (swapYZ P).map (fun x : S × Z × Y ↦ (x.1, f' x.2.1)) =
      P.map (fun x : S × Y × Z ↦ (x.1, f' x.2.2)) := by
    rw [swapYZ, PMF.map_comp]; rfl
  have hmap2 : P.map (fun x : S × Y × Z ↦ (x.1, f x.2.1)) =
      P.map (fun x : S × Y × Z ↦ (x.1, f' x.2.2)) :=
    pmf_map_eq_of_eq_on_pos P fun ⟨s, y, z⟩ hp ↦ congrArg (s, ·) (hdet s y z hp)
  rw [hmap, hmap2]

@[simp]
lemma sICapWedge_swapYZ {S Y Z : Type*} [Fintype S] [Finite Y] [Finite Z]
    (P : PMF (S × Y × Z)) : sICapWedge (swapYZ P) = sICapWedge P := by
  refine le_antisymm ?_ (sICapWedge_le_swapYZ P)
  simpa using sICapWedge_le_swapYZ (swapYZ P)

/-- Unique information `UI_∩^∧(S; Y \ Z) = I(S; Y) - SI_∩^∧(S; Y, Z)`. -/
def uIYCapWedge {S Y Z : Type*} [Fintype S] [Fintype Y] (P : PMF (S × Y × Z)) : ℝ :=
  miSY P - sICapWedge P

/-- Unique information `UI_∩^∧(S; Z \ Y) = I(S; Z) - SI_∩^∧(S; Y, Z)`. -/
def uIZCapWedge {S Y Z : Type*} [Fintype S] [Fintype Z] (P : PMF (S × Y × Z)) : ℝ :=
  miSZ P - sICapWedge P

/-- Complementary information `CI_∩^∧(S; Y, Z)` for `I_∩^∧`. -/
def cICapWedge {S Y Z : Type*} [Fintype S] [Fintype Y] [Fintype Z]
    (P : PMF (S × Y × Z)) : ℝ :=
  miSYZ P - miSY P - miSZ P + sICapWedge P

/-- Bundled deterministic common-information bivariate decomposition `I_∩^∧`. -/
def pidCapWedge (S Y Z : Type*) [Fintype S] [Fintype Y] [Fintype Z] : BivariatePID S Y Z where
  sI := sICapWedge
  cI := cICapWedge
  uIY := uIYCapWedge
  uIZ := uIZCapWedge

theorem isBivariatePID_capWedge (S Y Z : Type*) [Fintype S] [Fintype Y] [Fintype Z] :
    IsBivariatePID S Y Z sICapWedge cICapWedge uIYCapWedge uIZCapWedge :=
  isBivariatePID_of_sI sICapWedge

end CommonDeterministic

section GriffithHo

/-- Feasibility predicate for `SI_∩^GH(S; Y, Z)`:
`R` extends `P` and satisfies `I_R(S; Q | Y) = I_R(S; Q | Z) = 0`. -/
def IsCommonGH {S Y Z Q : Type*} [Fintype S] [Fintype Y] [Fintype Z] [Fintype Q]
    (P : PMF (S × Y × Z)) (R : PMF (S × Y × Z × Q)) : Prop :=
  R.map (fun x ↦ (x.1, x.2.1, x.2.2.1)) = P ∧
  condMutualInfo (R.map fun x ↦ (x.1, x.2.2.2, x.2.1)) = 0 ∧
  condMutualInfo (R.map fun x ↦ (x.1, x.2.2.2, x.2.2.1)) = 0

lemma IsCommonGH.swapYZ {S Y Z Q : Type*} [Fintype S] [Fintype Y] [Fintype Z] [Fintype Q]
    {P : PMF (S × Y × Z)} {R : PMF (S × Y × Z × Q)}
    (h : IsCommonGH P R) :
    IsCommonGH (Papers.arxiv_2204_10982.swapYZ P)
      (R.map fun x : S × Y × Z × Q ↦ (x.1, x.2.2.1, x.2.1, x.2.2.2)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [PMF.map_comp, ← h.1, swapYZ_def, PMF.map_comp]
    congr 1
  · rw [PMF.map_comp]; exact h.2.2
  · rw [PMF.map_comp]; exact h.2.1

/-- Griffith–Ho shared information `SI_∩^GH(S; Y, Z)`. -/
def sICapGH {S Y Z : Type*} [Fintype S] [Fintype Y] [Fintype Z]
    (P : PMF (S × Y × Z)) : ℝ :=
  sSup { r : ℝ | ∃ (Q : Type) (_ : Fintype Q) (R : PMF (S × Y × Z × Q)),
    IsCommonGH P R ∧ r = mutualInfo (R.map fun x : S × Y × Z × Q ↦ (x.1, x.2.2.2)) }

lemma sICapGH_def {S Y Z : Type*} [Fintype S] [Fintype Y] [Fintype Z]
    (P : PMF (S × Y × Z)) :
    sICapGH P = sSup { r : ℝ | ∃ (Q : Type) (_ : Fintype Q) (R : PMF (S × Y × Z × Q)),
      IsCommonGH P R ∧ r = mutualInfo (R.map fun x : S × Y × Z × Q ↦ (x.1, x.2.2.2)) } := rfl

private lemma mutualInfo_commonGH_le_miSY {S Y Z Q : Type*} [Fintype S] [Fintype Y] [Fintype Z]
    [Fintype Q] {P : PMF (S × Y × Z)} {R : PMF (S × Y × Z × Q)} (hR : IsCommonGH P R) :
    mutualInfo (R.map fun x : S × Y × Z × Q ↦ (x.1, x.2.2.2)) ≤ miSY P := by
  let T : PMF (S × Q × Y) := R.map fun x : S × Y × Z × Q ↦ (x.1, x.2.2.2, x.2.1)
  have h1 := miSYZ_eq_miSZ_add_cmiSYZ T
  have h2 := miSYZ_eq_miSY_add_cmiSZY T
  have hmSY : margSY T = R.map fun x : S × Y × Z × Q ↦ (x.1, x.2.2.2) := by
    rw [margSY, PMF.map_comp]; rfl
  have hmSZ : margSZ T = margSY P := by
    rw [margSZ, PMF.map_comp, ← hR.1, margSY, PMF.map_comp]; rfl
  have hc1 : cmiSYZ T = 0 := hR.2.1
  have hc2 : 0 ≤ cmiSZY T := cmiSZY_nonneg T
  rw [miSZ_def, hmSZ] at h1
  rw [miSY_def, hmSY] at h2
  rw [miSY_def]
  linarith

private lemma mutualInfo_commonGH_le_miSZ {S Y Z Q : Type*} [Fintype S] [Fintype Y] [Fintype Z]
    [Fintype Q] {P : PMF (S × Y × Z)} {R : PMF (S × Y × Z × Q)} (hR : IsCommonGH P R) :
    mutualInfo (R.map fun x : S × Y × Z × Q ↦ (x.1, x.2.2.2)) ≤ miSZ P := by
  have hswap := mutualInfo_commonGH_le_miSY hR.swapYZ
  rw [miSY_swapYZ] at hswap
  refine le_trans ?_ hswap
  rw [PMF.map_comp]
  exact le_rfl

lemma bddAbove_sICapGH {S Y Z : Type*} [Fintype S] [Fintype Y] [Fintype Z]
    (P : PMF (S × Y × Z)) :
    BddAbove { r : ℝ | ∃ (Q : Type) (_ : Fintype Q) (R : PMF (S × Y × Z × Q)),
      IsCommonGH P R ∧ r = mutualInfo (R.map fun x : S × Y × Z × Q ↦ (x.1, x.2.2.2)) } :=
  ⟨min (miSY P) (miSZ P), by
    rintro _ ⟨Q, _, R, hR, rfl⟩
    exact le_min (mutualInfo_commonGH_le_miSY hR) (mutualInfo_commonGH_le_miSZ hR)⟩

private lemma exists_commonGH_of_commonDeterministic {S Y Z Q : Type*}
    [Fintype S] [Fintype Y] [Fintype Z] [Fintype Q]
    (P : PMF (S × Y × Z)) {f : Y → Q} {f' : Z → Q} (hdet : IsCommonDeterministic P f f') :
    ∃ R : PMF (S × Y × Z × Q), IsCommonGH P R ∧
      (R.map fun x : S × Y × Z × Q ↦ (x.1, x.2.2.2)) =
        P.map (fun x : S × Y × Z ↦ (x.1, f x.2.1)) := by
  classical
  let R : PMF (S × Y × Z × Q) := P.map fun x : S × Y × Z ↦ (x.1, x.2.1, x.2.2, f x.2.1)
  have hR_ext : R.map (fun x ↦ (x.1, x.2.1, x.2.2.1)) = P := by
    dsimp only [R]
    rw [PMF.map_comp]
    exact PMF.map_id P
  have hR_Y : condMutualInfo (R.map fun x ↦ (x.1, x.2.2.2, x.2.1)) = 0 := by
    rw [condMutualInfo_eq_zero_iff]
    intro s q y
    let T : PMF (S × Q × Y) := R.map fun x ↦ (x.1, x.2.2.2, x.2.1)
    have hT_sy : T = (margSY P).map (fun u : S × Y ↦ (u.1, f u.2, u.2)) := by
      dsimp only [T, R]
      rw [margSY, PMF.map_comp, PMF.map_comp]
      rfl
    have hT_y : T.map (fun x ↦ (x.2.1, x.2.2)) = (margY P).map (fun y' : Y ↦ (f y', y')) := by
      dsimp only [T, R]
      rw [margY, PMF.map_comp, PMF.map_comp, PMF.map_comp]
      rfl
    have hT_margZ : T.map (fun x ↦ x.2.2) = margY P := by
      dsimp only [T, R]
      rw [margY, PMF.map_comp, PMF.map_comp]; rfl
    have hT_margXZ : T.map (fun x ↦ (x.1, x.2.2)) = margSY P := by
      dsimp only [T, R]
      rw [margSY, PMF.map_comp, PMF.map_comp]; rfl
    rw [hT_margZ, hT_margXZ]
    by_cases hqy : q = f y
    · subst hqy
      have h1 : prob T (s, f y, y) = prob (margSY P) (s, y) := by
        rw [hT_sy, prob_map, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single s]
        · rw [Finset.sum_eq_single y]
          · simp
          · intro y' _ hy'
            simp only [Prod.mk.injEq]
            rw [ite_eq_right]
            rintro ⟨_, _, rfl⟩
            exact hy' rfl
          · simp
        · intro s' _ hs'
          refine Finset.sum_eq_zero fun y' _ ↦ ?_
          simp only [Prod.mk.injEq]
          rw [ite_eq_right]
          rintro ⟨rfl, _, _⟩
          exact hs' rfl
        · simp
      have h2 : prob (T.map fun x ↦ (x.2.1, x.2.2)) (f y, y) = prob (margY P) y := by
        rw [hT_y, prob_map, Finset.sum_eq_single y]
        · simp
        · intro y' _ hy'
          simp only [Prod.mk.injEq]
          rw [ite_eq_right]
          rintro ⟨_, rfl⟩
          exact hy' rfl
        · simp
      rw [h1, h2]
    · have h1 : prob T (s, q, y) = 0 := by
        rw [hT_sy, prob_map, Fintype.sum_prod_type]
        refine Finset.sum_eq_zero fun s' _ ↦ Finset.sum_eq_zero fun y' _ ↦ ?_
        split_ifs with heq
        · simp only [Prod.mk.injEq] at heq
          exact absurd (heq.2.1.trans (congrArg f heq.2.2.symm)) hqy
        · rfl
      have h2 : prob (T.map fun x ↦ (x.2.1, x.2.2)) (q, y) = 0 := by
        rw [hT_y, prob_map]
        refine Finset.sum_eq_zero fun y' _ ↦ ?_
        split_ifs with heq
        · simp only [Prod.mk.injEq] at heq
          exact absurd (heq.1.trans (congrArg f heq.2.symm)) hqy
        · rfl
      rw [h1, h2]
      simp
  have hR_Z : condMutualInfo (R.map fun x ↦ (x.1, x.2.2.2, x.2.2.1)) = 0 := by
    rw [condMutualInfo_eq_zero_iff]
    intro s q z
    let T : PMF (S × Q × Z) := R.map fun x ↦ (x.1, x.2.2.2, x.2.2.1)
    have hT_eq : T = P.map (fun x : S × Y × Z ↦ (x.1, f' x.2.2, x.2.2)) := by
      dsimp only [T, R]
      rw [PMF.map_comp]
      exact pmf_map_eq_of_eq_on_pos P fun ⟨s', y', z'⟩ hp ↦ by
        simp only [Function.comp_apply, hdet s' y' z' hp]
    have hT_sz : T = (margSZ P).map (fun u : S × Z ↦ (u.1, f' u.2, u.2)) := by
      rw [hT_eq, margSZ, PMF.map_comp]; rfl
    have hT_z : T.map (fun x ↦ (x.2.1, x.2.2)) = (margZ P).map (fun z' : Z ↦ (f' z', z')) := by
      rw [hT_eq, margZ, PMF.map_comp, PMF.map_comp]; rfl
    have hT_margZ : T.map (fun x ↦ x.2.2) = margZ P := by
      rw [hT_eq, margZ, PMF.map_comp]; rfl
    have hT_margXZ : T.map (fun x ↦ (x.1, x.2.2)) = margSZ P := by
      rw [hT_eq, margSZ, PMF.map_comp]; rfl
    rw [hT_margZ, hT_margXZ]
    by_cases hqz : q = f' z
    · subst hqz
      have h1 : prob T (s, f' z, z) = prob (margSZ P) (s, z) := by
        rw [hT_sz, prob_map, Fintype.sum_prod_type, Finset.sum_eq_single s]
        · rw [Finset.sum_eq_single z]
          · simp
          · intro z' _ hz'
            simp only [Prod.mk.injEq]
            rw [ite_eq_right]
            rintro ⟨_, _, rfl⟩
            exact hz' rfl
          · simp
        · intro s' _ hs'
          refine Finset.sum_eq_zero fun z' _ ↦ ?_
          simp only [Prod.mk.injEq]
          rw [ite_eq_right]
          rintro ⟨rfl, _, _⟩
          exact hs' rfl
        · simp
      have h2 : prob (T.map fun x ↦ (x.2.1, x.2.2)) (f' z, z) = prob (margZ P) z := by
        rw [hT_z, prob_map, Finset.sum_eq_single z]
        · simp
        · intro z' _ hz'
          simp only [Prod.mk.injEq]
          rw [ite_eq_right]
          rintro ⟨_, rfl⟩
          exact hz' rfl
        · simp
      rw [h1, h2]
    · have h1 : prob T (s, q, z) = 0 := by
        rw [hT_sz, prob_map, Fintype.sum_prod_type]
        refine Finset.sum_eq_zero fun s' _ ↦ Finset.sum_eq_zero fun z' _ ↦ ?_
        split_ifs with heq
        · simp only [Prod.mk.injEq] at heq
          exact absurd (heq.2.1.trans (congrArg f' heq.2.2.symm)) hqz
        · rfl
      have h2 : prob (T.map fun x ↦ (x.2.1, x.2.2)) (q, z) = 0 := by
        rw [hT_z, prob_map]
        refine Finset.sum_eq_zero fun z' _ ↦ ?_
        split_ifs with heq
        · simp only [Prod.mk.injEq] at heq
          exact absurd (heq.1.trans (congrArg f' heq.2.symm)) hqz
        · rfl
      rw [h1, h2]
      simp
  refine ⟨R, ⟨hR_ext, hR_Y, hR_Z⟩, ?_⟩
  dsimp only [R]
  rw [PMF.map_comp]
  rfl

lemma zero_mem_sICapGH_set {S Y Z : Type*} [Fintype S] [Fintype Y] [Fintype Z]
    (P : PMF (S × Y × Z)) :
    (0 : ℝ) ∈ { r : ℝ | ∃ (Q : Type) (_ : Fintype Q) (R : PMF (S × Y × Z × Q)),
      IsCommonGH P R ∧ r = mutualInfo (R.map fun x : S × Y × Z × Q ↦ (x.1, x.2.2.2)) } := by
  obtain ⟨Q, _, f, f', hdet, h0⟩ := zero_mem_sICapWedge_set P
  obtain ⟨R, hR, hmap⟩ := exists_commonGH_of_commonDeterministic P hdet
  exact ⟨Q, inferInstance, R, hR, hmap ▸ h0⟩

lemma sICapWedge_le_sICapGH {S Y Z : Type*} [Fintype S] [Fintype Y] [Fintype Z]
    (P : PMF (S × Y × Z)) : sICapWedge P ≤ sICapGH P := by
  refine csSup_le ⟨0, zero_mem_sICapWedge_set P⟩ ?_
  rintro _ ⟨Q, _, f, f', hdet, rfl⟩
  obtain ⟨R, hR, hmap⟩ := exists_commonGH_of_commonDeterministic P hdet
  exact le_csSup (bddAbove_sICapGH P) ⟨Q, inferInstance, R, hR, hmap ▸ rfl⟩

lemma sICapGH_nonneg {S Y Z : Type*} [Fintype S] [Fintype Y] [Fintype Z]
    (P : PMF (S × Y × Z)) : 0 ≤ sICapGH P :=
  (sICapWedge_nonneg P).trans (sICapWedge_le_sICapGH P)

private lemma sICapGH_le_swapYZ {S Y Z : Type*} [Fintype S] [Fintype Y] [Fintype Z]
    (P : PMF (S × Y × Z)) : sICapGH P ≤ sICapGH (swapYZ P) := by
  refine csSup_le ⟨0, zero_mem_sICapGH_set P⟩ ?_
  rintro _ ⟨Q, _, R, hR, rfl⟩
  refine le_csSup (bddAbove_sICapGH (swapYZ P))
    ⟨Q, inferInstance, R.map fun x ↦ (x.1, x.2.2.1, x.2.1, x.2.2.2), hR.swapYZ, ?_⟩
  rw [PMF.map_comp]; rfl

@[simp]
lemma sICapGH_swapYZ {S Y Z : Type*} [Fintype S] [Fintype Y] [Fintype Z]
    (P : PMF (S × Y × Z)) : sICapGH (swapYZ P) = sICapGH P := by
  refine le_antisymm ?_ (sICapGH_le_swapYZ P)
  simpa using sICapGH_le_swapYZ (swapYZ P)

/-- Unique information `UI_∩^GH(S; Y \ Z) = I(S; Y) - SI_∩^GH(S; Y, Z)`. -/
def uIYCapGH {S Y Z : Type*} [Fintype S] [Fintype Y] [Fintype Z]
    (P : PMF (S × Y × Z)) : ℝ :=
  miSY P - sICapGH P

/-- Unique information `UI_∩^GH(S; Z \ Y) = I(S; Z) - SI_∩^GH(S; Y, Z)`. -/
def uIZCapGH {S Y Z : Type*} [Fintype S] [Fintype Y] [Fintype Z]
    (P : PMF (S × Y × Z)) : ℝ :=
  miSZ P - sICapGH P

/-- Complementary information `CI_∩^GH(S; Y, Z)` for `I_∩^GH`. -/
def cICapGH {S Y Z : Type*} [Fintype S] [Fintype Y] [Fintype Z]
    (P : PMF (S × Y × Z)) : ℝ :=
  miSYZ P - miSY P - miSZ P + sICapGH P

/-- Bundled Griffith–Ho common-information bivariate decomposition `I_∩^GH`. -/
def pidCapGH (S Y Z : Type*) [Fintype S] [Fintype Y] [Fintype Z] : BivariatePID S Y Z where
  sI := sICapGH
  cI := cICapGH
  uIY := uIYCapGH
  uIZ := uIZCapGH

theorem isBivariatePID_capGH (S Y Z : Type*) [Fintype S] [Fintype Y] [Fintype Z] :
    IsBivariatePID S Y Z sICapGH cICapGH uIYCapGH uIZCapGH :=
  isBivariatePID_of_sI sICapGH

end GriffithHo

end Papers.arxiv_2204_10982
