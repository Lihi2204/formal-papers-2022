module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Gitton, "Outer approximations of
   classical multi-network correlations", arXiv:2202.04103 (v1),
   https://arxiv.org/abs/2202.04103. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.Data.Fintype.Perm
public import Papers.arxiv_2202_04103.TensorNorms
public import Papers.arxiv_2202_04103.NetworkDefs
public import Papers.arxiv_2202_04103.PostselectedInflationDefs
public import Papers.arxiv_2202_04103.PostselectedInflationMain

/-!
# Triangle Network Fanout Inflation Correspondences

Formalizes Sections 8.3–8.4 of `arXiv:2202.04103v1` under standard Lean axioms:

1. **Three-strategy triangle network** ($\mathcal{N}^{(\mathrm{tr})}$): equality
   $\mathcal{I}^{(\mathrm{tr})}_{\mathrm{alt}}(n, 2) = \mathcal{I}^{(\mathrm{tr})}(n, 2)$ for all
   $n \ge 2$ (`triangle3FanoutAltSet_eq_minPostselectedSet`).
2. **One-strategy triangle network** ($\bar{\mathcal{N}}^{(\mathrm{tr})}$ at $n = 6, m = 2$):
   identification of $\bar{\mathcal{I}}^{(\mathrm{tr})}(6, 2)$ with `postselectedInflationSet`
   (`mem_triangle1PostselectedSet_iff_postselectedInflationSet`), equality
   $\bar{\mathcal{I}}^{(\mathrm{tr})}_{\mathrm{alt}}(6, 2) =
   \bar{\mathcal{I}}^{(\mathrm{tr})}(6, 2)$ (`triangle1FanoutAltSet_eq_postselectedSet`), and
   preservation under the extra three-copy single-agent marginal constraint
   (`triangle1FanoutAugmentedSet_eq_postselectedAugmentedSet`).

## Source correspondence

In `general_convex_out_approx.tex` (`arXiv:2202.04103v1`):
- Section 8.3 (, ,
  –`2`): `triangleNetwork3`, `triangle3MinPostselectedSet`,
  `triangle3FanoutAltSet`, `triangle3FanoutAltSet_eq_minPostselectedSet`.
- Section 8.4 (,
  , ,
  lines 3345–3386): `triangleNetwork1`, `triangle1PostselectedSet`,
  `mem_triangle1PostselectedSet_iff_postselectedInflationSet`, `OffDiagSix`,
  `triangle1FanoutAltSet`, `triangle1FanoutAltSet_eq_postselectedSet`, and extra marginal lemmas.

## Formalization Notes

None.
-/

public section
noncomputable section
namespace Papers.arxiv_2202_04103
open scoped BigOperators ENNReal NNReal
open MeasureTheory Set
universe u

section PMFHelpers

private lemma pmf_map_equiv_apply {α β : Type*} (q : PMF α) (e : α ≃ β) (b : β) :
    (q.map e) b = q (e.symm b) := by
  classical
  rw [PMF.map_apply]; exact (tsum_eq_single (e.symm b) fun a ha ↦ by
    have hne : b ≠ e a := fun h ↦ ha (e.injective (by simp [h])); simp [hne]).trans (by simp)

private lemma pmf_map_equiv_inj {α β : Type*} (e : α ≃ β) {p q : PMF α}
    (h : p.map e = q.map e) : p = q := by
  ext a; have ha := congrArg (fun ν ↦ ν (e a)) h
  rwa [pmf_map_equiv_apply, pmf_map_equiv_apply, e.symm_apply_apply] at ha

private lemma uniformFintype_map_equiv {α : Type*} [Fintype α] [Nonempty α] (e : α ≃ α) :
    (PMF.uniformFintype α).map e = PMF.uniformFintype α := by
  ext a; rw [pmf_map_equiv_apply, PMF.uniformFintype_apply, PMF.uniformFintype_apply]

private lemma uniform_perm_map_mulRight {β : Type*} {n : ℕ} (σ₀ : Equiv.Perm (Fin n))
    (F : Equiv.Perm (Fin n) → β) :
    (PMF.uniformFintype (Equiv.Perm (Fin n))).map (fun σ ↦ F (σ * σ₀)) =
      (PMF.uniformFintype (Equiv.Perm (Fin n))).map F := by
  have h := congrArg (PMF.map F) (uniformFintype_map_equiv (Equiv.mulRight σ₀))
  rwa [PMF.map_comp] at h

private lemma uniform_perm_bind_mulRight {β : Type*} {n : ℕ} (σ₀ : Equiv.Perm (Fin n))
    (F : Equiv.Perm (Fin n) → PMF β) :
    (PMF.uniformFintype (Equiv.Perm (Fin n))).bind (fun σ ↦ F (σ * σ₀)) =
      (PMF.uniformFintype (Equiv.Perm (Fin n))).bind F := by
  have h := congrArg (·.bind F) (uniformFintype_map_equiv (Equiv.mulRight σ₀))
  rwa [PMF.bind_map] at h

private lemma prod_eq_bind_map {α β : Type*} (p : PMF α) (q : PMF β) :
    p.prod q = p.bind fun a ↦ q.map (Prod.mk a) := by
  classical
  ext ⟨a, b⟩
  rw [PMF.prod_apply, PMF.bind_apply, tsum_eq_single a]
  · rw [PMF.map_apply, tsum_eq_single b]
    · simp
    · intro b' hb'; simp [hb'.symm]
  · intro a' ha'
    have h0 : (q.map (Prod.mk a')) (a, b) = 0 := by
      rw [PMF.map_apply]
      have hne : ∀ b' : β, (a, b) ≠ (a', b') := fun b' h ↦ ha' (Prod.mk.inj h).1.symm
      simp [hne]
    rw [h0, mul_zero]

private lemma prod_map_fn {α β γ : Type*} (μ : PMF α) (ν : PMF β) (f : α × β → γ) :
    (μ.prod ν).map f = μ.bind fun a ↦ ν.map fun b ↦ f (a, b) := by
  rw [prod_eq_bind_map, PMF.map_bind]
  exact congrArg (μ.bind ·) (funext fun a ↦ PMF.map_comp _ _ _)

private lemma measurableSet_pi2_fiber {Ω α : Type*} {n m : ℕ} [MeasurableSpace Ω]
    (F : Fin n → Fin m → Ω → α) (hF : ∀ i j a, MeasurableSet {ω : Ω | F i j ω = a})
    (g : Fin n → Fin m → α) : MeasurableSet {ω : Ω | (fun i j ↦ F i j ω) = g} := by
  have hset : {ω : Ω | (fun i j ↦ F i j ω) = g} =
      ⋂ i : Fin n, ⋂ j : Fin m, {ω : Ω | F i j ω = g i j} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    exact ⟨fun h i j ↦ congrFun (congrFun h i) j, fun h ↦ funext fun i ↦ funext fun j ↦ h i j⟩
  rw [hset]; exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ hF i j (g i j)

private lemma exists_pmf_of_partition {Ω I : Type*} [Finite I] [MeasurableSpace Ω]
    (Λ : Measure Ω) [IsProbabilityMeasure Λ] (Φ : Ω → I)
    (hΦ : ∀ x : I, MeasurableSet {ω | Φ ω = x}) :
    ∃ Λ_fin : PMF I, (∀ x, Λ_fin x = Λ {ω | Φ ω = x}) ∧
      ∀ {β : Type*} (K : I → PMF β) (a : β), (∫⁻ ω, K (Φ ω) a ∂Λ) = (Λ_fin.bind K) a := by
  classical
  let _ := Fintype.ofFinite I
  have hsum1 : ∑ x : I, Λ {ω | Φ ω = x} = 1 := by
    rw [← measure_biUnion_finset (s := Finset.univ) (f := fun x ↦ {ω | Φ ω = x})
      (fun x₁ _ x₂ _ hne ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (h1.symm.trans h2))
      (fun x _ ↦ hΦ x),
      (by ext ω; simp : (⋃ x ∈ (Finset.univ : Finset I), {ω | Φ ω = x}) = Set.univ), measure_univ]
  refine ⟨PMF.ofFintype (fun x ↦ Λ {ω | Φ ω = x}) hsum1, fun _ ↦ rfl, fun K a ↦ ?_⟩
  have hlin : (fun ω ↦ K (Φ ω) a) =
      fun ω ↦ ∑ x : I, ({ω' | Φ ω' = x}).indicator (fun _ ↦ K x a) ω := by
    ext ω; rw [Finset.sum_eq_single_of_mem (Φ ω) (Finset.mem_univ _) fun x _ hne ↦
      Set.indicator_of_notMem (fun (h : Φ ω = x) ↦ hne h.symm) _, Set.indicator_of_mem rfl]
  rw [hlin, lintegral_finsetSum' Finset.univ
    fun x _ ↦ (Measurable.indicator measurable_const (hΦ x)).aemeasurable,
    PMF.bind_apply, tsum_fintype]
  exact Finset.sum_congr rfl fun x _ ↦ by
    rw [lintegral_indicator (hΦ x), lintegral_const, Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter, mul_comm]; rfl

private lemma pmf_bind_eq_lintegral {I β : Type*} [Finite I] [MeasurableSpace I]
    [MeasurableSingletonClass I] (Λ : PMF I) (K : I → PMF β) (a : β) :
    (∫⁻ x : I, K x a ∂Λ.toMeasure) = (Λ.bind K) a := by
  let _ := Fintype.ofFinite I
  rw [PMF.bind_apply, tsum_fintype, MeasureTheory.lintegral_fintype]
  exact Finset.sum_congr rfl fun x _ ↦ by
    rw [PMF.toMeasure_apply_singleton Λ x (MeasurableSet.singleton x), mul_comm]

private lemma nonempty_of_pmf_fin3 {Out : Type*} (p : PMF (Fin 3 → Out)) : Nonempty Out := by
  by_contra h; have : IsEmpty (Fin 3 → Out) := ⟨fun f ↦ h ⟨f 0⟩⟩
  exact zero_ne_one ((tsum_empty : ∑' x : Fin 3 → Out, p x = 0).symm.trans p.tsum_coe)

end PMFHelpers

section TriangleNetwork3

/-- Three-strategy triangle network $\mathcal{N}^{(\mathrm{tr})}$ with $\nu = \mathrm{id}$ and
cyclic connectivity `(1, 2)`, `(2, 0)`, `(0, 1)`. -/
@[expose] def triangleNetwork3 : SingleNetwork where
  numStrategies := 3; numAgents := 3; numSources := 3
  inputArity := fun _ ↦ 2; strategyMap := fun p ↦ p
  connMap := fun p i ↦ match p with
    | ⟨0, _⟩ => if i.1 = 0 then 1 else 2 | ⟨1, _⟩ => if i.1 = 0 then 2 else 0
    | ⟨2, _⟩ => if i.1 = 0 then 0 else 1

instance instNeZeroTriangleNetwork3NumStrategies :
    NeZero triangleNetwork3.numStrategies := ⟨by decide⟩
instance instNeZeroTriangleNetwork3NumAgents : NeZero triangleNetwork3.numAgents := ⟨by decide⟩
instance instNeZeroTriangleNetwork3NumSources : NeZero triangleNetwork3.numSources := ⟨by decide⟩
instance instNeZeroTriangleNetwork3InputArity (k : Fin triangleNetwork3.numStrategies) :
    NeZero (triangleNetwork3.inputArity k) := ⟨by simp [triangleNetwork3]⟩
@[simp] theorem triangleNetwork3_numStrategies : triangleNetwork3.numStrategies = 3 := by rfl
@[simp] theorem triangleNetwork3_numAgents : triangleNetwork3.numAgents = 3 := by rfl
@[simp] theorem triangleNetwork3_numSources : triangleNetwork3.numSources = 3 := by rfl
@[simp] theorem triangleNetwork3_strategyMap : triangleNetwork3.strategyMap = id := by rfl
@[simp] theorem triangleNetwork3_inputArity (k : Fin triangleNetwork3.numStrategies) :
    triangleNetwork3.inputArity k = 2 := by rfl
@[simp] theorem triangleNetwork3_connMap (p : Fin triangleNetwork3.numAgents) :
    triangleNetwork3.connMap p = match p with
      | ⟨0, _⟩ => fun i ↦ if i.1 = 0 then ⟨1, by decide⟩ else ⟨2, by decide⟩
      | ⟨1, _⟩ => fun i ↦ if i.1 = 0 then ⟨2, by decide⟩ else ⟨0, by decide⟩
      | ⟨2, _⟩ => fun i ↦ if i.1 = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩ := by
  fin_cases p <;> rfl

/-- Constructs a joint outcome in `SingleOutcome triangleNetwork3 Out` from agent outcomes. -/
def mkTriangle3Outcome {Out : Fin triangleNetwork3.numStrategies → Type*}
    (a : Out 0) (b : Out 1) (c : Out 2) : SingleOutcome triangleNetwork3 Out
  | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨2, _⟩ => c
/-- Definitional unfolding of `mkTriangle3Outcome`. -/
theorem mkTriangle3Outcome_def {Out : Fin triangleNetwork3.numStrategies → Type*}
    (a : Out 0) (b : Out 1) (c : Out 2) : mkTriangle3Outcome a b c =
      fun p : Fin triangleNetwork3.numAgents ↦
        match p with | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨2, _⟩ => c := by rfl
@[simp, grind =] theorem mkTriangle3Outcome_zero
    {Out : Fin triangleNetwork3.numStrategies → Type*} (a : Out 0) (b : Out 1) (c : Out 2) :
    mkTriangle3Outcome a b c 0 = a := by rfl
@[simp, grind =] theorem mkTriangle3Outcome_one {Out : Fin triangleNetwork3.numStrategies → Type*}
    (a : Out 0) (b : Out 1) (c : Out 2) : mkTriangle3Outcome a b c 1 = b := by rfl
@[simp, grind =] theorem mkTriangle3Outcome_two {Out : Fin triangleNetwork3.numStrategies → Type*}
    (a : Out 0) (b : Out 1) (c : Out 2) : mkTriangle3Outcome a b c 2 = c := by rfl
/-- Eta reconstruction for `SingleOutcome triangleNetwork3 Out`. -/
theorem mkTriangle3Outcome_eta {Out : Fin triangleNetwork3.numStrategies → Type*}
    (x : SingleOutcome triangleNetwork3 Out) : mkTriangle3Outcome (x 0) (x 1) (x 2) = x := by
  funext p; fin_cases p <;> rfl

/-- Deterministic strategy triple `(A, B, C)` on `Fin n × Fin n` for `triangleNetwork3`. -/
abbrev Triangle3Matrices (Out : Fin triangleNetwork3.numStrategies → Type u) (n : ℕ) : Type u :=
  (Fin n → Fin n → Out 0) × (Fin n → Fin n → Out 1) × (Fin n → Fin n → Out 2)

/-- Action of $(S_n)^3$ on `Triangle3Matrices Out n` permuting source labels cyclically. -/
def triangle3Permute {Out : Fin triangleNetwork3.numStrategies → Type u} {n : ℕ}
    (τ σ π : Equiv.Perm (Fin n)) (M : Triangle3Matrices Out n) : Triangle3Matrices Out n :=
  (fun i j ↦ M.1 (τ i) (σ j), fun k l ↦ M.2.1 (σ k) (π l), fun p q ↦ M.2.2 (π p) (τ q))
/-- Definitional unfolding of `triangle3Permute`. -/
theorem triangle3Permute_def {Out : Fin triangleNetwork3.numStrategies → Type u} {n : ℕ}
    (τ σ π : Equiv.Perm (Fin n)) (M : Triangle3Matrices Out n) : triangle3Permute τ σ π M =
      (fun i j ↦ M.1 (τ i) (σ j), fun k l ↦ M.2.1 (σ k) (π l),
       fun p q ↦ M.2.2 (π p) (τ q)) := by rfl
@[simp, grind =] theorem triangle3Permute_fst {Out : Fin triangleNetwork3.numStrategies → Type u}
    {n : ℕ} (τ σ π : Equiv.Perm (Fin n)) (M : Triangle3Matrices Out n) (i j : Fin n) :
    (triangle3Permute τ σ π M).1 i j = M.1 (τ i) (σ j) := by rfl
@[simp, grind =] theorem triangle3Permute_snd_fst
    {Out : Fin triangleNetwork3.numStrategies → Type u} {n : ℕ} (τ σ π : Equiv.Perm (Fin n))
    (M : Triangle3Matrices Out n) (k l : Fin n) :
    (triangle3Permute τ σ π M).2.1 k l = M.2.1 (σ k) (π l) := by rfl
@[simp, grind =] theorem triangle3Permute_snd_snd
    {Out : Fin triangleNetwork3.numStrategies → Type u} {n : ℕ} (τ σ π : Equiv.Perm (Fin n))
    (M : Triangle3Matrices Out n) (p q : Fin n) :
    (triangle3Permute τ σ π M).2.2 p q = M.2.2 (π p) (τ q) := by rfl

/-- Diagonal two-copy marginal `(A₀₀, B₀₀, C₀₀), (A₁₁, B₁₁, C₁₁)` for `2 ≤ n`. -/
def triangle3Diag {Out : Fin triangleNetwork3.numStrategies → Type u} {n : ℕ} (h2 : 2 ≤ n)
    (M : Triangle3Matrices Out n) :
    SingleOutcome triangleNetwork3 Out × SingleOutcome triangleNetwork3 Out :=
  let i0 : Fin n := ⟨0, by omega⟩; let i1 : Fin n := ⟨1, by omega⟩
  (mkTriangle3Outcome (M.1 i0 i0) (M.2.1 i0 i0) (M.2.2 i0 i0),
   mkTriangle3Outcome (M.1 i1 i1) (M.2.1 i1 i1) (M.2.2 i1 i1))
/-- Definitional unfolding of `triangle3Diag`. -/
theorem triangle3Diag_def {Out : Fin triangleNetwork3.numStrategies → Type u} {n : ℕ}
    (h2 : 2 ≤ n) (M : Triangle3Matrices Out n) :
    triangle3Diag h2 M = let i0 : Fin n := ⟨0, by omega⟩; let i1 : Fin n := ⟨1, by omega⟩
      (mkTriangle3Outcome (M.1 i0 i0) (M.2.1 i0 i0) (M.2.2 i0 i0),
       mkTriangle3Outcome (M.1 i1 i1) (M.2.1 i1 i1) (M.2.2 i1 i1)) := by rfl

private def triangle3MinEval {Out : Fin triangleNetwork3.numStrategies → Type u} {n : ℕ}
    (M : Triangle3Matrices Out n) (α β γ : Fin 2 → Fin n) :
    SingleOutcome triangleNetwork3 Out × SingleOutcome triangleNetwork3 Out :=
  (mkTriangle3Outcome (M.1 (β 0) (γ 0)) (M.2.1 (γ 0) (α 0)) (M.2.2 (α 0) (β 0)),
   mkTriangle3Outcome (M.1 (β 1) (γ 1)) (M.2.1 (γ 1) (α 1)) (M.2.2 (α 1) (β 1)))

/-- Minimal pair-postselected `PMF` on two copies of `triangleNetwork3`. -/
def triangle3MinPostselectedPMF {Out : Fin triangleNetwork3.numStrategies → Type u} {n : ℕ}
    (h2 : 2 ≤ n) (M : Triangle3Matrices Out n) :
    PMF (SingleOutcome triangleNetwork3 Out × SingleOutcome triangleNetwork3 Out) :=
  let ν := uniformDistinctPMF (Fin 2) n (by simpa using h2) (by omega)
  (ν.prod (ν.prod ν)).map fun (α, β, γ) ↦ triangle3MinEval M α β γ
/-- Definitional unfolding of `triangle3MinPostselectedPMF`. -/
theorem triangle3MinPostselectedPMF_def {Out : Fin triangleNetwork3.numStrategies → Type u}
    {n : ℕ} (h2 : 2 ≤ n) (M : Triangle3Matrices Out n) :
    triangle3MinPostselectedPMF h2 M =
      let ν := uniformDistinctPMF (Fin 2) n (by simpa using h2) (by omega)
      (ν.prod (ν.prod ν)).map fun (α, β, γ) ↦
        (mkTriangle3Outcome (M.1 (β 0) (γ 0)) (M.2.1 (γ 0) (α 0)) (M.2.2 (α 0) (β 0)),
         mkTriangle3Outcome (M.1 (β 1) (γ 1)) (M.2.1 (γ 1) (α 1)) (M.2.2 (α 1) (β 1))) := by rfl

private def triangle3BaseEmb {n : ℕ} (h2 : 2 ≤ n) : Fin 2 ↪ Fin n where
  toFun := ![⟨0, by omega⟩, ⟨1, by omega⟩]
  inj' c₁ c₂ h := by
    fin_cases c₁ <;> fin_cases c₂ <;> first | rfl | exact absurd (congrArg Fin.val h) (by simp)

private lemma triangle3MinPostselectedPMF_eq_perm
    {Out : Fin triangleNetwork3.numStrategies → Type u} {n : ℕ} (h2 : 2 ≤ n)
    (M : Triangle3Matrices Out n) : triangle3MinPostselectedPMF h2 M =
      let μ := PMF.uniformFintype (Equiv.Perm (Fin n))
      μ.bind fun π ↦ μ.bind fun τ ↦ μ.map fun σ ↦
        triangle3Diag h2 (triangle3Permute τ σ π M) := by
  classical
  let e₀ := triangle3BaseEmb h2
  have hν : uniformDistinctPMF (Fin 2) n (by simpa using h2) (by omega) =
      (PMF.uniformFintype (Equiv.Perm (Fin n))).map (fun π (c : Fin 2) ↦ π (e₀ c)) := by
    have : Nonempty (Fin 2 ↪ Fin n) := ⟨e₀⟩
    rw [uniformDistinctPMF_eq_map_embedding, ← uniformFintype_perm_map_embedding e₀, PMF.map_comp]
    rfl
  dsimp only [triangle3MinPostselectedPMF]
  rw [hν, prod_map_fn]; simp_rw [prod_map_fn, PMF.bind_map, PMF.map_comp]; rfl

/-- Minimal postselected inflation set $\mathcal{I}^{(\mathrm{tr})}(n, m = 2)$ for the
three-strategy triangle network. -/
def triangle3MinPostselectedSet (Out : Fin triangleNetwork3.numStrategies → Type u) (n : ℕ) :
    Set (PMF (SingleOutcome triangleNetwork3 Out)) :=
  {p | ∃ (h2 : 2 ≤ n) (Ω : Type u) (_ : MeasurableSpace Ω) (Λ : Measure Ω)
      (_ : IsProbabilityMeasure Λ) (A : ∀ k : Fin 3, Fin n → Fin n → Ω → Out k)
      (_ : ∀ k i j a, MeasurableSet {ω : Ω | A k i j ω = a}),
      ∀ y, (∫⁻ ω, triangle3MinPostselectedPMF h2
        (fun i j ↦ A 0 i j ω, fun k l ↦ A 1 k l ω, fun p' q' ↦ A 2 p' q' ω) y ∂Λ) =
        p.prod p y}
/-- Definitional unfolding of `triangle3MinPostselectedSet`. -/
theorem triangle3MinPostselectedSet_def (Out : Fin triangleNetwork3.numStrategies → Type u)
    (n : ℕ) : triangle3MinPostselectedSet Out n =
      {p | ∃ (h2 : 2 ≤ n) (Ω : Type u) (_ : MeasurableSpace Ω) (Λ : Measure Ω)
          (_ : IsProbabilityMeasure Λ) (A : ∀ k : Fin 3, Fin n → Fin n → Ω → Out k)
          (_ : ∀ k i j a, MeasurableSet {ω : Ω | A k i j ω = a}),
          ∀ y, (∫⁻ ω, triangle3MinPostselectedPMF h2
            (fun i j ↦ A 0 i j ω, fun k l ↦ A 1 k l ω, fun p' q' ↦ A 2 p' q' ω) y ∂Λ) =
            p.prod p y} := by rfl

/-- Finite LP characterization of `triangle3MinPostselectedSet`. -/
theorem mem_triangle3MinPostselectedSet_iff_LP
    (Out : Fin triangleNetwork3.numStrategies → Type u) [∀ k, Finite (Out k)] (n : ℕ)
    (p : PMF (SingleOutcome triangleNetwork3 Out)) :
    p ∈ triangle3MinPostselectedSet Out n ↔
      ∃ (h2 : 2 ≤ n) (Λ : PMF (Triangle3Matrices Out n)),
        Λ.bind (triangle3MinPostselectedPMF h2) = p.prod p := by
  classical
  change (∃ h2 Ω hΩ Λ hΛ A hA, _) ↔ _; constructor
  · rintro ⟨h2, Ω, hΩ, Λ, hΛ, A, hA, heq⟩
    let Φ : Ω → Triangle3Matrices Out n :=
      fun ω ↦ (fun i j ↦ A 0 i j ω, fun k l ↦ A 1 k l ω, fun p' q' ↦ A 2 p' q' ω)
    have hΦ : ∀ M : Triangle3Matrices Out n, MeasurableSet {ω | Φ ω = M} := fun M ↦ by
      rw [show {ω | Φ ω = M} = {ω | (fun i j ↦ A 0 i j ω) = M.1} ∩
          ({ω | (fun k l ↦ A 1 k l ω) = M.2.1} ∩ {ω | (fun p' q' ↦ A 2 p' q' ω) = M.2.2}) from by
        ext ω; exact Prod.ext_iff.trans (and_congr_right fun _ ↦ Prod.ext_iff)]
      exact (measurableSet_pi2_fiber (A 0) (hA 0) M.1).inter
        ((measurableSet_pi2_fiber (A 1) (hA 1) M.2.1).inter
         (measurableSet_pi2_fiber (A 2) (hA 2) M.2.2))
    obtain ⟨Λ_fin, _, hbind⟩ := exists_pmf_of_partition Λ Φ hΦ
    exact ⟨h2, Λ_fin, PMF.ext fun y ↦
      (hbind (triangle3MinPostselectedPMF h2) y).symm.trans (heq y)⟩
  · rintro ⟨h2, Λ, heq⟩
    let _ : MeasurableSpace (Triangle3Matrices Out n) := ⊤
    have _ : MeasurableSingletonClass (Triangle3Matrices Out n) := ⟨fun _ ↦ trivial⟩
    let A : ∀ k : Fin 3, Fin n → Fin n → Triangle3Matrices Out n → Out k
      | ⟨0, _⟩ => fun i j M ↦ M.1 i j | ⟨1, _⟩ => fun k l M ↦ M.2.1 k l
      | ⟨2, _⟩ => fun p' q' M ↦ M.2.2 p' q'
    refine ⟨h2, Triangle3Matrices Out n, ⊤, Λ.toMeasure, inferInstance, A,
      (fun _ _ _ _ ↦ MeasurableSpace.measurableSet_top), fun y ↦ ?_⟩
    rw [← heq]; exact pmf_bind_eq_lintegral Λ (triangle3MinPostselectedPMF h2) y

/-- Fanout inflation set $\mathcal{I}^{(\mathrm{tr})}_{\mathrm{alt}}(n, m = 2)$ for the
three-strategy triangle network (–`2`). -/
def triangle3FanoutAltSet (Out : Fin triangleNetwork3.numStrategies → Type u) (n : ℕ) :
    Set (PMF (SingleOutcome triangleNetwork3 Out)) :=
  {p | ∃ (h2 : 2 ≤ n) (q : PMF (Triangle3Matrices Out n)),
      (∀ τ σ π : Equiv.Perm (Fin n), q.map (triangle3Permute τ σ π) = q) ∧
      q.map (triangle3Diag h2) = p.prod p}
/-- Definitional unfolding of `triangle3FanoutAltSet`. -/
theorem triangle3FanoutAltSet_def (Out : Fin triangleNetwork3.numStrategies → Type u) (n : ℕ) :
    triangle3FanoutAltSet Out n = {p | ∃ (h2 : 2 ≤ n) (q : PMF (Triangle3Matrices Out n)),
      (∀ τ σ π : Equiv.Perm (Fin n), q.map (triangle3Permute τ σ π) = q) ∧
      q.map (triangle3Diag h2) = p.prod p} := by rfl
/-- Membership characterization for `triangle3FanoutAltSet`. -/
@[simp, grind =] theorem mem_triangle3FanoutAltSet_iff
    (Out : Fin triangleNetwork3.numStrategies → Type u) (n : ℕ)
    (p : PMF (SingleOutcome triangleNetwork3 Out)) :
    p ∈ triangle3FanoutAltSet Out n ↔ ∃ (h2 : 2 ≤ n) (q : PMF (Triangle3Matrices Out n)),
      (∀ τ σ π : Equiv.Perm (Fin n), q.map (triangle3Permute τ σ π) = q) ∧
      q.map (triangle3Diag h2) = p.prod p := Iff.rfl

/-- Equivalence $\mathcal{I}^{(\mathrm{tr})}_{\mathrm{alt}}(n, 2) =
\mathcal{I}^{(\mathrm{tr})}(n, 2)$ for the three-strategy triangle network. -/
theorem triangle3FanoutAltSet_eq_minPostselectedSet
    (Out : Fin triangleNetwork3.numStrategies → Type u) [∀ k, Finite (Out k)] (n : ℕ) :
    triangle3FanoutAltSet Out n = triangle3MinPostselectedSet Out n := by
  ext p; rw [mem_triangle3FanoutAltSet_iff, mem_triangle3MinPostselectedSet_iff_LP]
  let μ := PMF.uniformFintype (Equiv.Perm (Fin n))
  constructor
  · rintro ⟨h2, q, hsym, hmarg⟩; refine ⟨h2, q, ?_⟩
    rw [funext (triangle3MinPostselectedPMF_eq_perm h2), PMF.bind_comm]
    have hbind : (μ.bind fun π ↦ q.bind fun a ↦ μ.bind fun τ ↦ μ.map fun σ ↦
        triangle3Diag h2 (triangle3Permute τ σ π a)) = μ.bind fun π ↦ μ.bind fun τ ↦
        μ.bind fun σ ↦ (q.map (triangle3Permute τ σ π)).map (triangle3Diag h2) := by
      refine congrArg (μ.bind ·) (funext fun π ↦ ?_); rw [PMF.bind_comm]
      refine congrArg (μ.bind ·) (funext fun τ ↦ ?_); simp_rw [← PMF.bind_pure_comp]
      rw [PMF.bind_comm]; exact congrArg (μ.bind ·) (funext fun σ ↦ by
        rw [PMF.bind_pure_comp, PMF.bind_pure_comp, PMF.map_comp, ← PMF.bind_pure_comp]; rfl)
    rw [hbind]; simp_rw [hsym, hmarg, PMF.bind_const]
  · rintro ⟨h2, Λ, heq⟩
    let q : PMF (Triangle3Matrices Out n) := Λ.bind fun M ↦
      μ.bind fun π ↦ μ.bind fun τ ↦ μ.map fun σ ↦ triangle3Permute τ σ π M
    refine ⟨h2, q, fun τ₀ σ₀ π₀ ↦ ?_, ?_⟩
    · have hinner (M : Triangle3Matrices Out n) (π : Equiv.Perm (Fin n)) :
          ((μ.bind fun τ ↦ μ.map fun σ ↦ triangle3Permute τ σ π M).map
            (triangle3Permute τ₀ σ₀ π₀)) =
            μ.bind fun τ ↦ μ.map fun σ ↦ triangle3Permute τ σ (π * π₀) M := by
        rw [PMF.map_bind, show (fun τ ↦ (μ.map fun σ ↦ triangle3Permute τ σ π M).map
            (triangle3Permute τ₀ σ₀ π₀)) =
            fun τ ↦ μ.map fun σ ↦ triangle3Permute (τ * τ₀) σ (π * π₀) M from funext fun τ ↦ by
          rw [PMF.map_comp]
          exact uniform_perm_map_mulRight σ₀ (fun σ ↦ triangle3Permute (τ * τ₀) σ (π * π₀) M)]
        exact uniform_perm_bind_mulRight τ₀
          (fun τ ↦ (PMF.uniformFintype (Equiv.Perm (Fin n))).map
            fun σ ↦ triangle3Permute τ σ (π * π₀) M)
      dsimp only [q]; rw [PMF.map_bind]
      refine congrArg (Λ.bind ·) (funext fun M ↦ ?_); rw [PMF.map_bind]; simp_rw [hinner M]
      exact uniform_perm_bind_mulRight π₀
        (fun π ↦ μ.bind fun τ ↦ μ.map fun σ ↦ triangle3Permute τ σ π M)
    · dsimp only [q]; rw [PMF.map_bind, ← heq, funext (triangle3MinPostselectedPMF_eq_perm h2)]
      simp_rw [PMF.map_bind, PMF.map_comp]; rfl

/-- Non-vacuity check: any deterministic outcome `PMF.pure a₀` belongs to
`triangle3FanoutAltSet Out n` whenever `2 ≤ n`. -/
theorem pure_mem_triangle3FanoutAltSet (Out : Fin triangleNetwork3.numStrategies → Type u)
    {n : ℕ} (h2 : 2 ≤ n) (a₀ : SingleOutcome triangleNetwork3 Out) :
    PMF.pure a₀ ∈ triangle3FanoutAltSet Out n := by
  let M₀ : Triangle3Matrices Out n := (fun _ _ ↦ a₀ 0, fun _ _ ↦ a₀ 1, fun _ _ ↦ a₀ 2)
  refine ⟨h2, PMF.pure M₀, fun τ σ π ↦ by rw [PMF.pure_map]; rfl, ?_⟩
  rw [PMF.pure_map, show triangle3Diag h2 M₀ = (a₀, a₀) from
    Prod.ext (mkTriangle3Outcome_eta a₀) (mkTriangle3Outcome_eta a₀)]
  ext ⟨x, y⟩; rw [PMF.prod_apply, PMF.pure_apply, PMF.pure_apply, PMF.pure_apply]
  by_cases hx : x = a₀ <;> by_cases hy : y = a₀ <;> simp [hx, hy, Prod.ext_iff]

end TriangleNetwork3

section TriangleNetwork1

/-- One-strategy triangle network $\bar{\mathcal{N}}^{(\mathrm{tr})}$ with $\nu \equiv 0$ and
cyclic connectivity `(1, 2)`, `(2, 0)`, `(0, 1)`. -/
@[expose] def triangleNetwork1 : SingleNetwork where
  numStrategies := 1; numAgents := 3; numSources := 3
  inputArity := fun _ ↦ 2; strategyMap := fun _ ↦ 0; connMap := triangleNetwork3.connMap

instance instNeZeroTriangleNetwork1NumStrategies :
    NeZero triangleNetwork1.numStrategies := ⟨by decide⟩
instance instNeZeroTriangleNetwork1NumAgents : NeZero triangleNetwork1.numAgents := ⟨by decide⟩
instance instNeZeroTriangleNetwork1NumSources : NeZero triangleNetwork1.numSources := ⟨by decide⟩
instance instNeZeroTriangleNetwork1InputArity (k : Fin triangleNetwork1.numStrategies) :
    NeZero (triangleNetwork1.inputArity k) := ⟨by simp [triangleNetwork1]⟩
@[simp] theorem triangleNetwork1_numStrategies : triangleNetwork1.numStrategies = 1 := by rfl
@[simp] theorem triangleNetwork1_numAgents : triangleNetwork1.numAgents = 3 := by rfl
@[simp] theorem triangleNetwork1_numSources : triangleNetwork1.numSources = 3 := by rfl
@[simp] theorem triangleNetwork1_strategyMap : triangleNetwork1.strategyMap = fun _ ↦ 0 := by rfl
@[simp] theorem triangleNetwork1_inputArity (k : Fin triangleNetwork1.numStrategies) :
    triangleNetwork1.inputArity k = 2 := by rfl
@[simp] theorem triangleNetwork1_connMap :
    triangleNetwork1.connMap = triangleNetwork3.connMap := by rfl

private def triangle1PostselectedEval {Out : Type u} (f : Fin 6 → Fin 6 → Out)
    (u : Fin 2 × Fin 3 → Fin 6) : (Fin 3 → Out) × (Fin 3 → Out) :=
  (fun p ↦ f (u (0, Fin.cast triangleNetwork1_numSources (triangleNetwork1.connMap p 0)))
    (u (0, Fin.cast triangleNetwork1_numSources (triangleNetwork1.connMap p 1))),
   fun p ↦ f (u (1, Fin.cast triangleNetwork1_numSources (triangleNetwork1.connMap p 0)))
    (u (1, Fin.cast triangleNetwork1_numSources (triangleNetwork1.connMap p 1))))

/-- Two-copy postselected `PMF` on `(Fin 3 → Out) × (Fin 3 → Out)`. -/
def triangle1PostselectedPMF {Out : Type u} (f : Fin 6 → Fin 6 → Out) :
    PMF ((Fin 3 → Out) × (Fin 3 → Out)) :=
  (uniformDistinctPMF (Fin 2 × Fin 3) 6 (by decide) (by decide)).map (triangle1PostselectedEval f)
/-- Definitional unfolding of `triangle1PostselectedPMF`. -/
theorem triangle1PostselectedPMF_def {Out : Type u} (f : Fin 6 → Fin 6 → Out) :
    triangle1PostselectedPMF f =
      (uniformDistinctPMF (Fin 2 × Fin 3) 6 (by decide) (by decide)).map fun u ↦
        (fun p ↦ f (u (0, Fin.cast triangleNetwork1_numSources (triangleNetwork1.connMap p 0)))
          (u (0, Fin.cast triangleNetwork1_numSources (triangleNetwork1.connMap p 1))),
         fun p ↦ f (u (1, Fin.cast triangleNetwork1_numSources (triangleNetwork1.connMap p 0)))
          (u (1, Fin.cast triangleNetwork1_numSources (triangleNetwork1.connMap p 1)))) := by
  rfl

/-- Postselected inflation set $\bar{\mathcal{I}}^{(\mathrm{tr})}(n = 6, m = 2)$. -/
def triangle1PostselectedSet (Out : Type u) : Set (PMF (Fin 3 → Out)) :=
  {p | ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (Λ : Measure Ω) (_ : IsProbabilityMeasure Λ)
      (A : Fin 6 → Fin 6 → Ω → Out) (_ : ∀ i j a, MeasurableSet {ω : Ω | A i j ω = a}),
      ∀ y, (∫⁻ ω, triangle1PostselectedPMF (fun i j ↦ A i j ω) y ∂Λ) = p.prod p y}
/-- Definitional unfolding of `triangle1PostselectedSet`. -/
theorem triangle1PostselectedSet_def (Out : Type u) : triangle1PostselectedSet Out =
    {p | ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (Λ : Measure Ω) (_ : IsProbabilityMeasure Λ)
        (A : Fin 6 → Fin 6 → Ω → Out) (_ : ∀ i j a, MeasurableSet {ω : Ω | A i j ω = a}),
        ∀ y, (∫⁻ ω, triangle1PostselectedPMF (fun i j ↦ A i j ω) y ∂Λ) =
          p.prod p y} := by rfl

/-- Finite LP characterization of `triangle1PostselectedSet`. -/
theorem mem_triangle1PostselectedSet_iff_LP (Out : Type u) [Finite Out] (p : PMF (Fin 3 → Out)) :
    p ∈ triangle1PostselectedSet Out ↔
      ∃ Λ : PMF (Fin 6 → Fin 6 → Out), Λ.bind triangle1PostselectedPMF = p.prod p := by
  classical
  change (∃ Ω hΩ Λ hΛ A hA, _) ↔ _; constructor
  · rintro ⟨Ω, hΩ, Λ, hΛ, A, hA, heq⟩
    obtain ⟨Λ_fin, _, hbind⟩ :=
      exists_pmf_of_partition Λ (fun ω i j ↦ A i j ω) (measurableSet_pi2_fiber A hA)
    exact ⟨Λ_fin, PMF.ext fun y ↦ (hbind triangle1PostselectedPMF y).symm.trans (heq y)⟩
  · rintro ⟨Λ, heq⟩
    let _ : MeasurableSpace (Fin 6 → Fin 6 → Out) := ⊤
    have _ : MeasurableSingletonClass (Fin 6 → Fin 6 → Out) := ⟨fun _ ↦ trivial⟩
    refine ⟨Fin 6 → Fin 6 → Out, ⊤, Λ.toMeasure, inferInstance, (fun i j f ↦ f i j),
      (fun _ _ _ ↦ MeasurableSpace.measurableSet_top), fun y ↦ ?_⟩
    rw [← heq]; exact pmf_bind_eq_lintegral Λ triangle1PostselectedPMF y

/-- The 30 off-diagonal agent indices `(i, j)` with `i ≠ j` in `Fin 6 × Fin 6`. -/
abbrev OffDiagSix : Type := {ij : Fin 6 × Fin 6 // ij.1 ≠ ij.2}

/-- Action of `σ ∈ Perm (Fin 6)` on `OffDiagSix → Out`. -/
def offDiagPermute {Out : Type u} (σ : Equiv.Perm (Fin 6)) (a : OffDiagSix → Out) :
    OffDiagSix → Out := fun ij ↦ a ⟨(σ ij.1.1, σ ij.1.2), fun h ↦ ij.2 (σ.injective h)⟩
/-- Definitional unfolding of `offDiagPermute`. -/
theorem offDiagPermute_def {Out : Type u} (σ : Equiv.Perm (Fin 6)) (a : OffDiagSix → Out) :
    offDiagPermute σ a =
      fun ij ↦ a ⟨(σ ij.1.1, σ ij.1.2), fun h ↦ ij.2 (σ.injective h)⟩ := by rfl

/-- Extension of `a : OffDiagSix → Out` to `Fin 6 → Fin 6 → Out` using default `o₀` on `i = j`. -/
def extendOffDiag {Out : Type u} (o₀ : Out) (a : OffDiagSix → Out) : Fin 6 → Fin 6 → Out :=
  fun i j ↦ if hij : i ≠ j then a ⟨(i, j), hij⟩ else o₀
/-- Definitional unfolding of `extendOffDiag`. -/
theorem extendOffDiag_def {Out : Type u} (o₀ : Out) (a : OffDiagSix → Out) :
    extendOffDiag o₀ a = fun i j ↦ if hij : i ≠ j then a ⟨(i, j), hij⟩ else o₀ := by rfl

/-- Known two-copy marginal `(A₀₁, A₁₂, A₂₀), (A₃₄, A₄₅, A₅₃)`. -/
def triangle1Diag {Out : Type u} (a : OffDiagSix → Out) : (Fin 3 → Out) × (Fin 3 → Out) :=
  (![a ⟨(0, 1), by decide⟩, a ⟨(1, 2), by decide⟩, a ⟨(2, 0), by decide⟩],
   ![a ⟨(3, 4), by decide⟩, a ⟨(4, 5), by decide⟩, a ⟨(5, 3), by decide⟩])
/-- Definitional unfolding of `triangle1Diag`. -/
theorem triangle1Diag_def {Out : Type u} (a : OffDiagSix → Out) : triangle1Diag a =
    (![a ⟨(0, 1), by decide⟩, a ⟨(1, 2), by decide⟩, a ⟨(2, 0), by decide⟩],
     ![a ⟨(3, 4), by decide⟩, a ⟨(4, 5), by decide⟩, a ⟨(5, 3), by decide⟩]) := by rfl

private def triangle1BaseEmb : (Fin 2 × Fin 3) ↪ Fin 6 where
  toFun | (0, 0) => 2 | (0, 1) => 0 | (0, 2) => 1 | (1, 0) => 5 | (1, 1) => 3 | (1, 2) => 4
  inj' := by decide

private lemma perm_avg_of_offDiagPermInv {Out β : Type*} (q : PMF (OffDiagSix → Out))
    (hsym : ∀ σ : Equiv.Perm (Fin 6), q.map (offDiagPermute σ) = q)
    (F : (OffDiagSix → Out) → β) :
    (q.bind fun a ↦ (PMF.uniformFintype (Equiv.Perm (Fin 6))).map fun σ ↦
      F (offDiagPermute σ a)) = q.map F := by
  let μ := PMF.uniformFintype (Equiv.Perm (Fin 6))
  simp_rw [← PMF.bind_pure_comp]
  change (q.bind fun a ↦ μ.bind fun σ ↦ PMF.pure (F (offDiagPermute σ a))) = _
  rw [PMF.bind_comm, show (μ.bind fun σ ↦ q.bind fun a ↦ PMF.pure (F (offDiagPermute σ a))) =
      μ.bind fun _ ↦ q.map F from congrArg (μ.bind ·) (funext fun σ ↦
    ((PMF.bind_pure_comp _ q).symm.trans (PMF.map_comp _ _ _).symm).trans
      (congrArg (PMF.map F) (hsym σ)))]
  rw [PMF.bind_const]; exact (PMF.bind_pure_comp F q).symm

private lemma triangle1PostselectedPMF_eq_perm {Out : Type u} (f : Fin 6 → Fin 6 → Out) :
    triangle1PostselectedPMF f = (PMF.uniformFintype (Equiv.Perm (Fin 6))).map fun σ ↦
      triangle1Diag (offDiagPermute σ (fun ij : OffDiagSix ↦ f ij.1.1 ij.1.2)) := by
  classical
  have hν : uniformDistinctPMF (Fin 2 × Fin 3) 6 (by decide) (by decide) =
      (PMF.uniformFintype (Equiv.Perm (Fin 6))).map (fun σ x ↦ σ (triangle1BaseEmb x)) := by
    have : Nonempty ((Fin 2 × Fin 3) ↪ Fin 6) := ⟨triangle1BaseEmb⟩
    rw [uniformDistinctPMF_eq_map_embedding, ← uniformFintype_perm_map_embedding triangle1BaseEmb,
      PMF.map_comp]; rfl
  rw [triangle1PostselectedPMF_def, hν, PMF.map_comp]
  exact congrArg ((PMF.uniformFintype (Equiv.Perm (Fin 6))).map ·) (funext fun σ ↦ by
    apply Prod.ext <;> funext p <;> fin_cases p <;> rfl)

private def triangle1OutEquiv (Out : Type u) :
    (Fin 2 → ConfigOutcome triangleNetwork1.toMultiNetwork (fun _ ↦ Out) 0) ≃
      (Fin 3 → Out) × (Fin 3 → Out) where
  toFun x := (x 0, x 1); invFun y := ![y.1, y.2]
  left_inv x := by funext c; fin_cases c <;> rfl
  right_inv _ := rfl

private def triangle1StratEquiv (Out : Type u) :
    (Fin 6 → Fin 6 → Out) ≃
      DetInflationStrategy triangleNetwork1.toMultiNetwork (fun _ ↦ Out) 6 where
  toFun f _ v := f (v ⟨0, by simp [triangleNetwork1]⟩) (v ⟨1, by simp [triangleNetwork1]⟩)
  invFun g i j := g 0 fun r ↦ if r.1 = 0 then i else j
  left_inv _ := by ext i j; rfl
  right_inv g := by
    funext k v
    obtain rfl : k = 0 := Fin.ext (by simpa [triangleNetwork1] using Nat.lt_one_iff.mp k.2)
    dsimp only; congr 1; funext ⟨r, hr⟩
    have hr2 : r < 2 := by simpa [triangleNetwork1] using hr
    interval_cases r <;> rfl

private def triangle1BaseEmbM :
    (Fin 2 × Fin (triangleNetwork1.toMultiNetwork.numSources 0)) ↪ Fin 6 where
  toFun x := triangle1BaseEmb (x.1, ⟨x.2.1, x.2.2⟩)
  inj' x y h := by
    have h' := Prod.ext_iff.mp (triangle1BaseEmb.injective h)
    exact Prod.ext h'.1 (Fin.ext (congrArg Fin.val h'.2))

/-- `triangle1PostselectedSet Out` agrees identically with
`postselectedInflationSet triangleNetwork1.toMultiNetwork (fun _ ↦ Out) 6 2`. -/
theorem mem_triangle1PostselectedSet_iff_postselectedInflationSet (Out : Type u) [Finite Out]
    (p : PMF (Fin 3 → Out)) :
    p ∈ triangle1PostselectedSet Out ↔
      (fun _ : Fin triangleNetwork1.toMultiNetwork.numConfigs ↦ p) ∈
        postselectedInflationSet triangleNetwork1.toMultiNetwork (fun _ ↦ Out) 6 2 := by
  classical
  let M := triangleNetwork1.toMultiNetwork
  let p' : ∀ c : Fin M.numConfigs, PMF (ConfigOutcome M (fun _ ↦ Out) c) := fun _ ↦ p
  change p ∈ triangle1PostselectedSet Out ↔ p' ∈ postselectedInflationSet M (fun _ ↦ Out) 6 2
  rw [mem_triangle1PostselectedSet_iff_LP, mem_postselectedInflationSet_iff_LP]
  have hcompat : ∀ (hnm0 : M.numSources 0 * 2 ≤ 6) (f : Fin 6 → Fin 6 → Out),
      (detPostselectedPMF M 6 2 (by decide) 0 hnm0 (triangle1StratEquiv Out f)).map
          (triangle1OutEquiv Out) = triangle1PostselectedPMF f := fun hnm0 f ↦ by
    have hν : uniformDistinctPMF (Fin 2 × Fin (M.numSources 0)) 6
        (by simpa [Fintype.card_prod, Nat.mul_comm] using hnm0) (by decide) =
        (PMF.uniformFintype (Equiv.Perm (Fin 6))).map (fun σ x ↦ σ (triangle1BaseEmbM x)) := by
      have : Nonempty ((Fin 2 × Fin (M.numSources 0)) ↪ Fin 6) := ⟨triangle1BaseEmbM⟩
      rw [uniformDistinctPMF_eq_map_embedding,
        ← uniformFintype_perm_map_embedding triangle1BaseEmbM, PMF.map_comp]; rfl
    rw [detPostselectedPMF_def, hν, PMF.map_comp, PMF.map_comp, triangle1PostselectedPMF_eq_perm]
    exact congrArg ((PMF.uniformFintype (Equiv.Perm (Fin 6))).map ·) (funext fun σ ↦ by
      dsimp only [Function.comp_apply]; rw [postselectedEval_def]
      apply Prod.ext <;> funext q <;> fin_cases q <;> rfl)
  constructor
  · rintro ⟨Λ, heq⟩; have hnm0 : M.numSources 0 * 2 ≤ 6 := by simp [M]
    refine ⟨by decide, fun _ ↦ hnm0, Λ.map (triangle1StratEquiv Out), fun c ↦ ?_⟩
    obtain rfl : c = 0 := Fin.ext (by simp [M])
    refine pmf_map_equiv_inj (triangle1OutEquiv Out) ?_
    rw [PMF.bind_map, PMF.map_bind]
    change (Λ.bind fun f ↦ (detPostselectedPMF M 6 2 (by decide) 0 hnm0
        (triangle1StratEquiv Out f)).map (triangle1OutEquiv Out)) =
      (powPMF 2 (p' 0)).map (triangle1OutEquiv Out)
    simp_rw [hcompat hnm0, heq]; rw [show p' 0 = p from rfl, ← powPMF_two_map_prod p]; rfl
  · rintro ⟨hn, hnm, Λ, heq⟩; refine ⟨Λ.map (triangle1StratEquiv Out).symm, ?_⟩
    rw [PMF.bind_map]
    have hbind : (Λ.bind fun g ↦ triangle1PostselectedPMF ((triangle1StratEquiv Out).symm g)) =
        (Λ.bind (detPostselectedPMF M 6 2 hn 0 (hnm 0))).map (triangle1OutEquiv Out) := by
      rw [PMF.map_bind]; exact congrArg (Λ.bind ·) (funext fun g ↦
        by simpa using (hcompat (hnm 0) ((triangle1StratEquiv Out).symm g)).symm)
    change (Λ.bind fun g ↦ triangle1PostselectedPMF ((triangle1StratEquiv Out).symm g)) = _
    rw [hbind, heq 0]; exact powPMF_two_map_prod p

/-- Fanout inflation set $\bar{\mathcal{I}}^{(\mathrm{tr})}_{\mathrm{alt}}(n = 6, m = 2)$ for the
one-strategy triangle network. -/
def triangle1FanoutAltSet (Out : Type u) : Set (PMF (Fin 3 → Out)) :=
  {p | ∃ q : PMF (OffDiagSix → Out),
      (∀ σ : Equiv.Perm (Fin 6), q.map (offDiagPermute σ) = q) ∧
      q.map triangle1Diag = p.prod p}
/-- Definitional unfolding of `triangle1FanoutAltSet`. -/
theorem triangle1FanoutAltSet_def (Out : Type u) : triangle1FanoutAltSet Out =
    {p | ∃ q : PMF (OffDiagSix → Out), (∀ σ : Equiv.Perm (Fin 6), q.map (offDiagPermute σ) = q) ∧
        q.map triangle1Diag = p.prod p} := by rfl
/-- Membership characterization for `triangle1FanoutAltSet`. -/
@[simp, grind =] theorem mem_triangle1FanoutAltSet_iff (Out : Type u) (p : PMF (Fin 3 → Out)) :
    p ∈ triangle1FanoutAltSet Out ↔ ∃ q : PMF (OffDiagSix → Out),
      (∀ σ : Equiv.Perm (Fin 6), q.map (offDiagPermute σ) = q) ∧
      q.map triangle1Diag = p.prod p := Iff.rfl

/-- $S_6$-symmetrization mapping `Λ : PMF (Fin 6 → Fin 6 → Out)` onto an $S_6$-invariant
fanout witness `PMF (OffDiagSix → Out)`. -/
def triangle1Symmetrize {Out : Type u} (Λ : PMF (Fin 6 → Fin 6 → Out)) :
    PMF (OffDiagSix → Out) :=
  Λ.bind fun f ↦ (PMF.uniformFintype (Equiv.Perm (Fin 6))).map
    fun σ (ij : OffDiagSix) ↦ f (σ ij.1.1) (σ ij.1.2)
/-- Definitional unfolding of `triangle1Symmetrize`. -/
theorem triangle1Symmetrize_def {Out : Type u} (Λ : PMF (Fin 6 → Fin 6 → Out)) :
    triangle1Symmetrize Λ = Λ.bind fun f ↦ (PMF.uniformFintype (Equiv.Perm (Fin 6))).map
      fun σ (ij : OffDiagSix) ↦ f (σ ij.1.1) (σ ij.1.2) := by rfl

private lemma triangle1Symmetrize_permInv {Out : Type u} (Λ : PMF (Fin 6 → Fin 6 → Out))
    (σ₀ : Equiv.Perm (Fin 6)) :
    (triangle1Symmetrize Λ).map (offDiagPermute σ₀) = triangle1Symmetrize Λ := by
  rw [triangle1Symmetrize_def, PMF.map_bind]; exact congrArg (Λ.bind ·) (funext fun f ↦ by
    rw [PMF.map_comp]
    exact uniform_perm_map_mulRight σ₀ (fun σ (ij : OffDiagSix) ↦ f (σ ij.1.1) (σ ij.1.2)))

private lemma triangle1Symmetrize_map {Out β : Type*} (Λ : PMF (Fin 6 → Fin 6 → Out))
    (F : (OffDiagSix → Out) → β) :
    (triangle1Symmetrize Λ).map F = Λ.bind fun f ↦
      (PMF.uniformFintype (Equiv.Perm (Fin 6))).map fun σ ↦
        F (offDiagPermute σ (fun ij : OffDiagSix ↦ f ij.1.1 ij.1.2)) := by
  rw [triangle1Symmetrize_def, PMF.map_bind]
  exact congrArg (Λ.bind ·) (funext fun f ↦ by rw [PMF.map_comp]; rfl)

private lemma extendOffDiag_restrict {Out : Type u} (o₀ : Out) (a : OffDiagSix → Out) :
    (fun ij : OffDiagSix ↦ extendOffDiag o₀ a ij.1.1 ij.1.2) = a := by
  ext ⟨⟨i, j⟩, hij⟩; simp [extendOffDiag, hij]

private lemma triangle1PostselectedPMF_bind_extendOffDiag {Out : Type u}
    (q : PMF (OffDiagSix → Out)) (hsym : ∀ σ : Equiv.Perm (Fin 6), q.map (offDiagPermute σ) = q)
    (o₀ : Out) :
    q.bind (fun a ↦ triangle1PostselectedPMF (extendOffDiag o₀ a)) = q.map triangle1Diag := by
  rw [show (fun a : OffDiagSix → Out ↦ triangle1PostselectedPMF (extendOffDiag o₀ a)) =
      fun a ↦ (PMF.uniformFintype (Equiv.Perm (Fin 6))).map fun σ ↦
        triangle1Diag (offDiagPermute σ a) from funext fun a ↦ by
      rw [triangle1PostselectedPMF_eq_perm]; simp_rw [extendOffDiag_restrict]]
  exact perm_avg_of_offDiagPermInv q hsym triangle1Diag

/-- Equivalence $\bar{\mathcal{I}}^{(\mathrm{tr})}_{\mathrm{alt}}(6, 2) =
\bar{\mathcal{I}}^{(\mathrm{tr})}(6, 2)$ for the one-strategy triangle network. -/
theorem triangle1FanoutAltSet_eq_postselectedSet (Out : Type u) [Finite Out] :
    triangle1FanoutAltSet Out = triangle1PostselectedSet Out := by
  ext p; rw [mem_triangle1FanoutAltSet_iff, mem_triangle1PostselectedSet_iff_LP]
  constructor
  · rintro ⟨q, hsym, hmarg⟩; obtain ⟨o₀⟩ := nonempty_of_pmf_fin3 p
    refine ⟨q.map (extendOffDiag o₀), ?_⟩
    rw [PMF.bind_map]; exact (triangle1PostselectedPMF_bind_extendOffDiag q hsym o₀).trans hmarg
  · rintro ⟨Λ, heq⟩; refine ⟨triangle1Symmetrize Λ, triangle1Symmetrize_permInv Λ, ?_⟩
    rw [triangle1Symmetrize_map]; simp_rw [← triangle1PostselectedPMF_eq_perm]; exact heq

/-- Three-copy single-agent postselected marginal `PMF` on `Out × Out × Out`. -/
def triangle1ThreeMarginalPMF {Out : Type u} (f : Fin 6 → Fin 6 → Out) :
    PMF (Out × Out × Out) :=
  (uniformDistinctPMF (Fin 6) 6 (by decide) (by decide)).map
    fun x ↦ (f (x 0) (x 1), f (x 2) (x 3), f (x 4) (x 5))
/-- Definitional unfolding of `triangle1ThreeMarginalPMF`. -/
theorem triangle1ThreeMarginalPMF_def {Out : Type u} (f : Fin 6 → Fin 6 → Out) :
    triangle1ThreeMarginalPMF f = (uniformDistinctPMF (Fin 6) 6 (by decide) (by decide)).map
      fun x ↦ (f (x 0) (x 1), f (x 2) (x 3), f (x 4) (x 5)) := by rfl

/-- Three-agent marginal evaluation `(A₀₁, A₂₃, A₄₅)` on the one-strategy fanout witness. -/
def triangle1FanoutMarg3 {Out : Type u} (a : OffDiagSix → Out) : Out × Out × Out :=
  (a ⟨(0, 1), by decide⟩, a ⟨(2, 3), by decide⟩, a ⟨(4, 5), by decide⟩)
/-- Definitional unfolding of `triangle1FanoutMarg3`. -/
theorem triangle1FanoutMarg3_def {Out : Type u} (a : OffDiagSix → Out) : triangle1FanoutMarg3 a =
    (a ⟨(0, 1), by decide⟩, a ⟨(2, 3), by decide⟩, a ⟨(4, 5), by decide⟩) := by rfl

private lemma triangle1ThreeMarginalPMF_eq_perm {Out : Type u} (f : Fin 6 → Fin 6 → Out) :
    triangle1ThreeMarginalPMF f = (PMF.uniformFintype (Equiv.Perm (Fin 6))).map fun σ ↦
      triangle1FanoutMarg3 (offDiagPermute σ (fun ij : OffDiagSix ↦ f ij.1.1 ij.1.2)) := by
  classical
  let eId := Function.Embedding.refl (Fin 6)
  have hν : uniformDistinctPMF (Fin 6) 6 (by decide) (by decide) =
      (PMF.uniformFintype (Equiv.Perm (Fin 6))).map (fun σ (i : Fin 6) ↦ σ i) := by
    have : Nonempty (Fin 6 ↪ Fin 6) := ⟨eId⟩
    rw [uniformDistinctPMF_eq_map_embedding,
      ← uniformFintype_perm_map_embedding eId, PMF.map_comp]; rfl
  rw [triangle1ThreeMarginalPMF_def, hν, PMF.map_comp]; rfl

private lemma triangle1_symmetrize_of_measure {Out : Type u} [Finite Out]
    {Ω : Type u} [MeasurableSpace Ω] (Λ : Measure Ω) [IsProbabilityMeasure Λ]
    (A : Fin 6 → Fin 6 → Ω → Out) (hA : ∀ i j a, MeasurableSet {ω : Ω | A i j ω = a}) :
    ∃ Λ_fin : PMF (Fin 6 → Fin 6 → Out),
      (∀ f, Λ_fin f = Λ {ω | (fun i j ↦ A i j ω) = f}) ∧
      (∀ y, (∫⁻ ω, triangle1PostselectedPMF (fun i j ↦ A i j ω) y ∂Λ) =
        ((triangle1Symmetrize Λ_fin).map triangle1Diag) y) ∧
      (∀ y, (∫⁻ ω, triangle1ThreeMarginalPMF (fun i j ↦ A i j ω) y ∂Λ) =
        ((triangle1Symmetrize Λ_fin).map triangle1FanoutMarg3) y) := by
  obtain ⟨Λ_fin, hΛ_fin, hbind⟩ :=
    exists_pmf_of_partition Λ (fun ω i j ↦ A i j ω) (measurableSet_pi2_fiber A hA)
  refine ⟨Λ_fin, hΛ_fin, fun y ↦ ?_, fun y ↦ ?_⟩
  · rw [triangle1Symmetrize_map]; simp_rw [← triangle1PostselectedPMF_eq_perm]; exact hbind _ y
  · rw [triangle1Symmetrize_map]; simp_rw [← triangle1ThreeMarginalPMF_eq_perm]; exact hbind _ y

/-- Extra three-copy single-agent marginal equivalence (fanout to postselected). -/
theorem triangle1ThreeMarginal_iff_fanoutMarg3_of_permInv {Out : Type u}
    (q : PMF (OffDiagSix → Out)) (hsym : ∀ σ : Equiv.Perm (Fin 6), q.map (offDiagPermute σ) = q)
    (o₀ : Out) (pMarg : PMF Out) :
    q.bind (fun a ↦ triangle1ThreeMarginalPMF (extendOffDiag o₀ a)) =
        pMarg.prod (pMarg.prod pMarg) ↔
      q.map triangle1FanoutMarg3 = pMarg.prod (pMarg.prod pMarg) := by
  rw [show (fun a : OffDiagSix → Out ↦ triangle1ThreeMarginalPMF (extendOffDiag o₀ a)) =
      fun a ↦ (PMF.uniformFintype (Equiv.Perm (Fin 6))).map fun σ ↦
        triangle1FanoutMarg3 (offDiagPermute σ a) from funext fun a ↦ by
      rw [triangle1ThreeMarginalPMF_eq_perm]; simp_rw [extendOffDiag_restrict],
    perm_avg_of_offDiagPermInv q hsym triangle1FanoutMarg3]

/-- Extra three-copy single-agent marginal equivalence (postselected to fanout). -/
theorem triangle1ThreeMarginal_iff_fanoutMarg3_symmetrize {Out : Type u} [Finite Out]
    {Ω : Type u} [MeasurableSpace Ω] (Λ : Measure Ω) [IsProbabilityMeasure Λ]
    (A : Fin 6 → Fin 6 → Ω → Out) (hA : ∀ i j a, MeasurableSet {ω : Ω | A i j ω = a})
    (pMarg : PMF Out) :
    ∃ Λ_fin : PMF (Fin 6 → Fin 6 → Out),
      (∀ f, Λ_fin f = Λ {ω | (fun i j ↦ A i j ω) = f}) ∧
      ((∀ y : Out × Out × Out,
          (∫⁻ ω, triangle1ThreeMarginalPMF (fun i j ↦ A i j ω) y ∂Λ) =
            pMarg.prod (pMarg.prod pMarg) y) ↔
        (triangle1Symmetrize Λ_fin).map triangle1FanoutMarg3 =
          pMarg.prod (pMarg.prod pMarg)) := by
  obtain ⟨Λ_fin, hΛ_fin, _, hint⟩ := triangle1_symmetrize_of_measure Λ A hA
  simp_rw [hint]; exact ⟨Λ_fin, hΛ_fin, fun h ↦ PMF.ext h, fun h y ↦ congrArg (fun ν ↦ ν y) h⟩

/-- Augmented postselected inflation set at `n = 6, m = 2` for `triangleNetwork1`. -/
def triangle1PostselectedAugmentedSet (Out : Type u) : Set (PMF (Fin 3 → Out)) :=
  {p | ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (Λ : Measure Ω) (_ : IsProbabilityMeasure Λ)
      (A : Fin 6 → Fin 6 → Ω → Out) (_ : ∀ i j a, MeasurableSet {ω : Ω | A i j ω = a}),
      (∀ y, (∫⁻ ω, triangle1PostselectedPMF (fun i j ↦ A i j ω) y ∂Λ) = p.prod p y) ∧
      (let pMarg := p.map (fun x : Fin 3 → Out ↦ x 0)
       ∀ y, (∫⁻ ω, triangle1ThreeMarginalPMF (fun i j ↦ A i j ω) y ∂Λ) =
         pMarg.prod (pMarg.prod pMarg) y)}
/-- Definitional unfolding of `triangle1PostselectedAugmentedSet`. -/
theorem triangle1PostselectedAugmentedSet_def (Out : Type u) :
    triangle1PostselectedAugmentedSet Out =
      {p | ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (Λ : Measure Ω) (_ : IsProbabilityMeasure Λ)
          (A : Fin 6 → Fin 6 → Ω → Out) (_ : ∀ i j a, MeasurableSet {ω : Ω | A i j ω = a}),
          (∀ y, (∫⁻ ω, triangle1PostselectedPMF (fun i j ↦ A i j ω) y ∂Λ) = p.prod p y) ∧
          (let pMarg := p.map (fun x : Fin 3 → Out ↦ x 0)
           ∀ y, (∫⁻ ω, triangle1ThreeMarginalPMF (fun i j ↦ A i j ω) y ∂Λ) =
             pMarg.prod (pMarg.prod pMarg) y)} := by rfl

/-- Augmented fanout inflation set at `n = 6, m = 2` for `triangleNetwork1`. -/
def triangle1FanoutAugmentedSet (Out : Type u) : Set (PMF (Fin 3 → Out)) :=
  {p | ∃ q : PMF (OffDiagSix → Out), (∀ σ : Equiv.Perm (Fin 6), q.map (offDiagPermute σ) = q) ∧
      q.map triangle1Diag = p.prod p ∧
      let pMarg := p.map (fun x : Fin 3 → Out ↦ x 0)
      q.map triangle1FanoutMarg3 = pMarg.prod (pMarg.prod pMarg)}
/-- Definitional unfolding of `triangle1FanoutAugmentedSet`. -/
theorem triangle1FanoutAugmentedSet_def (Out : Type u) : triangle1FanoutAugmentedSet Out =
    {p | ∃ q : PMF (OffDiagSix → Out), (∀ σ : Equiv.Perm (Fin 6), q.map (offDiagPermute σ) = q) ∧
        q.map triangle1Diag = p.prod p ∧
        let pMarg := p.map (fun x : Fin 3 → Out ↦ x 0)
        q.map triangle1FanoutMarg3 = pMarg.prod (pMarg.prod pMarg)} := by rfl
/-- Membership characterization for `triangle1FanoutAugmentedSet`. -/
@[simp, grind =] theorem mem_triangle1FanoutAugmentedSet_iff (Out : Type u)
    (p : PMF (Fin 3 → Out)) :
    p ∈ triangle1FanoutAugmentedSet Out ↔ ∃ q : PMF (OffDiagSix → Out),
      (∀ σ : Equiv.Perm (Fin 6), q.map (offDiagPermute σ) = q) ∧
      q.map triangle1Diag = p.prod p ∧
      let pMarg := p.map (fun x : Fin 3 → Out ↦ x 0)
      q.map triangle1FanoutMarg3 = pMarg.prod (pMarg.prod pMarg) := Iff.rfl

/-- Equivalence between `triangle1FanoutAugmentedSet Out` and
`triangle1PostselectedAugmentedSet Out`. -/
theorem triangle1FanoutAugmentedSet_eq_postselectedAugmentedSet (Out : Type u) [Finite Out] :
    triangle1FanoutAugmentedSet Out = triangle1PostselectedAugmentedSet Out := by
  classical
  ext p; rw [mem_triangle1FanoutAugmentedSet_iff, triangle1PostselectedAugmentedSet_def]
  let pMarg := p.map (fun x : Fin 3 → Out ↦ x 0)
  constructor
  · rintro ⟨q, hsym, hdiag, hmarg⟩; obtain ⟨o₀⟩ := nonempty_of_pmf_fin3 p
    let _ : MeasurableSpace (OffDiagSix → Out) := ⊤
    have _ : MeasurableSingletonClass (OffDiagSix → Out) := ⟨fun _ ↦ trivial⟩
    refine ⟨OffDiagSix → Out, ⊤, q.toMeasure, inferInstance,
      (fun i j a ↦ extendOffDiag o₀ a i j), (fun _ _ _ ↦ MeasurableSpace.measurableSet_top),
      fun y ↦ ?_, fun y ↦ ?_⟩
    · rw [pmf_bind_eq_lintegral q _ y,
        triangle1PostselectedPMF_bind_extendOffDiag q hsym o₀, hdiag]
    · rw [pmf_bind_eq_lintegral q _ y,
        (triangle1ThreeMarginal_iff_fanoutMarg3_of_permInv q hsym o₀ pMarg).mpr hmarg]
  · rintro ⟨Ω, hΩ, Λ, hΛ, A, hA, hdiag, hmarg⟩
    obtain ⟨Λ_fin, _, hdiag_eq, hmarg_eq⟩ := triangle1_symmetrize_of_measure Λ A hA
    exact ⟨triangle1Symmetrize Λ_fin, triangle1Symmetrize_permInv Λ_fin,
      PMF.ext fun y ↦ (hdiag_eq y).symm.trans (hdiag y),
      PMF.ext fun y ↦ (hmarg_eq y).symm.trans (hmarg y)⟩

/-- Every causally compatible one-strategy triangle distribution lies in
`triangle1FanoutAltSet Out`. -/
theorem singleCausalCompatibleSet_subset_triangle1FanoutAltSet (Out : Type u) [Fintype Out] :
    singleCausalCompatibleSet triangleNetwork1 (fun _ ↦ Out) ⊆ triangle1FanoutAltSet Out := by
  intro p hp; let q : PMF (Fin 3 → Out) := p
  have hq : q ∈ triangle1PostselectedSet Out := by
    rw [mem_triangle1PostselectedSet_iff_postselectedInflationSet]
    exact causalCompatibleSet_subset_postselectedInflationSet triangleNetwork1.toMultiNetwork
      (fun _ ↦ Out) (by decide) (fun c ↦ by fin_cases c; decide)
      ((mem_singleCausalCompatibleSet_iff_toMultiNetwork triangleNetwork1 (fun _ ↦ Out) p).mp hp)
  change q ∈ triangle1FanoutAltSet Out; rwa [triangle1FanoutAltSet_eq_postselectedSet]

/-- Non-vacuity check: any constant deterministic outcome `PMF.pure (fun _ ↦ o₀)` belongs to
`triangle1FanoutAugmentedSet Out`. -/
theorem pure_mem_triangle1FanoutAugmentedSet (Out : Type u) (o₀ : Out) :
    PMF.pure (fun _ : Fin 3 ↦ o₀) ∈ triangle1FanoutAugmentedSet Out := by
  let p : PMF (Fin 3 → Out) := PMF.pure (fun _ : Fin 3 ↦ o₀)
  refine ⟨PMF.pure (fun _ : OffDiagSix ↦ o₀), fun σ ↦ by rw [PMF.pure_map]; rfl, ?_, ?_⟩
  · rw [PMF.pure_map, show triangle1Diag (fun _ : OffDiagSix ↦ o₀) =
        (fun _ : Fin 3 ↦ o₀, fun _ : Fin 3 ↦ o₀) from by
      apply Prod.ext <;> funext i <;> fin_cases i <;> rfl]
    ext ⟨x, y⟩; rw [PMF.prod_apply, PMF.pure_apply, PMF.pure_apply, PMF.pure_apply]
    by_cases hx : x = fun _ ↦ o₀ <;> by_cases hy : y = fun _ ↦ o₀ <;> simp [hx, hy, Prod.ext_iff]
  · rw [show p.map (fun x : Fin 3 → Out ↦ x 0) = PMF.pure o₀ from PMF.pure_map _ _, PMF.pure_map]
    ext ⟨x, ⟨y, z⟩⟩; rw [PMF.prod_apply, PMF.prod_apply, PMF.pure_apply, PMF.pure_apply,
      PMF.pure_apply, PMF.pure_apply]
    by_cases hx : x = o₀ <;> by_cases hy : y = o₀ <;> by_cases hz : z = o₀ <;>
      simp [hx, hy, hz, Prod.ext_iff, triangle1FanoutMarg3]

end TriangleNetwork1

end Papers.arxiv_2202_04103
