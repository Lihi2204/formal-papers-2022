module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingming Zhu, Jiawen Zhang,
   "Characterisations for uniform amenability", arXiv:2208.04755,
   https://arxiv.org/abs/2208.04755. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2208_04755.Preliminaries
public import Papers.arxiv_2208_04755.GeneralCase
public import Papers.arxiv_2208_04755.AssociatedOperators
import PaperLib.GroupTheory.AsymptoticRigidity.OsajdaGroupProof
import PaperLib.GroupTheory.FreeGroup.HallSeparability
import TauCeti.GroupTheory.Amenable.FreeGroup
import TauCeti.GroupTheory.Amenable.DiscreteFoelner

/-!
# Counterexample to the Uniform $\ell^1$-Bounded Higson–Roe Question

This module formalizes Section 4 (`Questions`) of Jingming Zhu and Jiawen Zhang,
*"Characterisations for uniform amenability"*, `arXiv:2208.04755` (CC0 1.0), constructing the
residual-quotient sequence of the rank-$2$ free group $\mathbb{F}_2$ and resolving
`UniformL1HigsonRoeQuestion` in the negative:

- **Standard generating set and residual filtration of $\mathbb{F}_2$**: `freeGroupTwoGens`, its
  finiteness and generation (`finite_freeGroupTwoGens`, `ncard_freeGroupTwoGens_le`,
  `fact_closure_freeGroupTwoGens`), failure of finite index for $\{1\}$ and monotone chains
  intersecting to $\{1\}$ (`not_finiteIndex_bot_freeGroup_fin_two`,
  `not_finiteIndex_of_monotone_iInf_eq_bot`), and existence of a decreasing sequence
  $\mathbb{F}_2 \triangleright N_0 \triangleright N_1 \triangleright \cdots$ of finite-index
  normal subgroups with $\bigcap_{n \in \mathbb{N}} N_n = \{1\}$
  (`exists_residual_filtration_freeGroup_fin_two`).
- **Residual quotient sequence $G_n = \mathbb{F}_2 / N_n$**: `ResidualQuotientGroup`,
  `residualQuotientGens`, and verification of `HasUniformL1HigsonRoe (residualQuotientGens N)` via
  the constant Dirac maps $\xi_n(g) = \delta_{1_{G_n}}$ (`hasUniformL1HigsonRoe_residualQuotient`).
- **Non-amenability, failure of uniform Property A, and negative resolution**: lifting
  uniformly supported $\ell^2(G_n)_{1,+}$ vectors across large balls on which
  $\mathbb{F}_2 \twoheadrightarrow G_n$ is injective shows that $\{G_n\}_{n \in \mathbb{N}}$ is
  not uniformly amenable (`not_isUniformlyAmenableFamily_residualQuotient`), hence lacks uniform
  Property A (`not_hasUniformPropertyA_residualQuotient`), refuting
  `UniformL1HigsonRoeQuestion.{u, v}` in every universe pair (`not_uniformL1HigsonRoeQuestion`),
  as well as over singleton index sets for any finitely generated group without Property A
  (`not_uniformL1HigsonRoeQuestion_of_not_hasPropertyA`).

## Main declarations

- `freeGroupTwoGens`, `finite_freeGroupTwoGens`, `ncard_freeGroupTwoGens_le`,
  `fact_closure_freeGroupTwoGens`, `not_finiteIndex_bot_freeGroup_fin_two`,
  `not_finiteIndex_of_monotone_iInf_eq_bot`, `exists_residual_filtration_freeGroup_fin_two`.
- `ResidualQuotientGroup`, `residualQuotientGens`, `finite_residualQuotientGens`,
  `ncard_residualQuotientGens_le`, `fact_closure_residualQuotientGens`,
  `hasUniformL1HigsonRoe_residualQuotient`.
- `not_isUniformlyAmenableFamily_residualQuotient`, `not_hasUniformPropertyA_residualQuotient`,
  `not_uniformL1HigsonRoeQuestion`, `not_uniformL1HigsonRoeQuestion_of_not_hasPropertyA`.

## Source correspondence

Corresponds to `characterisations_for_uniform_amenability_rev.tex`
(`arXiv:2208.04755`, Section 4, lines 563–585):
-  — `UniformL1HigsonRoeQuestion` (in `Defs.lean`),
  `not_uniformL1HigsonRoeQuestion`.
-  — `freeGroupTwoGens`, `exists_residual_filtration_freeGroup_fin_two`,
  `ResidualQuotientGroup`, `residualQuotientGens`, `hasUniformL1HigsonRoe_residualQuotient`,
  `not_isUniformlyAmenableFamily_residualQuotient`, `not_hasUniformPropertyA_residualQuotient`.
- Remark after  (line 578) —
  `not_uniformL1HigsonRoeQuestion_of_not_hasPropertyA`.

## Formalization Notes

In  (lines 574–576 of
`characterisations_for_uniform_amenability_rev.tex`), the filtration of normal subgroups is
printed as `{1} = N_0 \triangleleft N_1 \triangleleft N_2 \triangleleft \cdots` with finite index
and trivial intersection. An increasing chain starting at `{1}` cannot consist of finite-index
subgroups of $\mathbb{F}_2$ (`not_finiteIndex_bot_freeGroup_fin_two`) nor intersect to $\{1\}$
unless $N_0 = \{1\}$, in which case $N_0$ still fails to have finite index
(`not_finiteIndex_of_monotone_iInf_eq_bot`); the intended residual filtration is a decreasing
sequence $\mathbb{F}_2 \triangleright N_0 \triangleright N_1 \triangleright N_2 \triangleright
\cdots$ (`Antitone N`) of finite-index normal subgroups with
$\bigcap_{n \in \mathbb{N}} N_n = \{1\}$ (`⨅ n, N n = ⊥`), so that the finite quotients
$G_n = \mathbb{F}_2 / N_n$ agree with $\mathbb{F}_2$ on arbitrarily large word-metric balls.
-/

public section

open scoped ENNReal Pointwise

namespace Papers.arxiv_2208_04755

open Group

/-! ### 1. Standard generating set and residual finite-index filtration of $\mathbb{F}_2$ -/

section FreeGroupFiltration

/-- The standard two-element generating set $\{a, b\}$ of the rank-$2$ free group
$\mathbb{F}_2 = \mathrm{FreeGroup}(\mathrm{Fin}\ 2)$. -/
@[expose] def freeGroupTwoGens : Set (FreeGroup (Fin 2)) :=
  {FreeGroup.of 0, FreeGroup.of 1}

/-- Definitional unfolding of `freeGroupTwoGens`. -/
lemma freeGroupTwoGens_def :
    freeGroupTwoGens = {FreeGroup.of 0, FreeGroup.of 1} := rfl

/-- Membership criterion for `freeGroupTwoGens`. -/
@[simp, grind =] lemma mem_freeGroupTwoGens_iff {g : FreeGroup (Fin 2)} :
    g ∈ freeGroupTwoGens ↔ g = FreeGroup.of 0 ∨ g = FreeGroup.of 1 := by
  simp [freeGroupTwoGens_def]

/-- The standard generating set `freeGroupTwoGens` of $\mathbb{F}_2$ is finite. -/
theorem finite_freeGroupTwoGens : freeGroupTwoGens.Finite := by
  rw [freeGroupTwoGens_def]
  exact (Set.finite_singleton _).insert _

/-- The standard generating set `freeGroupTwoGens` of $\mathbb{F}_2$ has cardinality at most $2$. -/
theorem ncard_freeGroupTwoGens_le : freeGroupTwoGens.ncard ≤ 2 := by
  rw [freeGroupTwoGens_def]
  exact (Set.ncard_insert_le _ _).trans (by simp)

/-- The standard two-element set `freeGroupTwoGens` generates $\mathbb{F}_2$. -/
instance fact_closure_freeGroupTwoGens : Fact (Subgroup.closure freeGroupTwoGens = ⊤) := by
  have hmem : ∀ z : FreeGroup (Fin 2), z ∈ Subgroup.closure freeGroupTwoGens := by
    intro z
    induction z using FreeGroup.induction_on with
    | one => exact Subgroup.one_mem _
    | of i =>
      fin_cases i
      · exact Subgroup.subset_closure (by simp)
      · exact Subgroup.subset_closure (by simp)
    | inv_of _ ih => exact Subgroup.inv_mem _ ih
    | mul _ _ ih₁ ih₂ => exact Subgroup.mul_mem _ ih₁ ih₂
  exact ⟨eq_top_iff.mpr fun z _ ↦ hmem z⟩

private lemma normal_and_finiteIndex_inf {G : Type*} [Group G] {H K : Subgroup G}
    (hH_norm : H.Normal) (hH_fi : H.FiniteIndex) (hK_norm : K.Normal) (hK_fi : K.FiniteIndex) :
    (H ⊓ K).Normal ∧ (H ⊓ K).FiniteIndex := by
  refine ⟨⟨fun g hg x ↦ ⟨hH_norm.conj_mem g hg.1 x, hK_norm.conj_mem g hg.2 x⟩⟩, ?_⟩
  let prodHom : G →* (G ⧸ H) × (G ⧸ K) :=
    MonoidHom.prod (QuotientGroup.mk' H) (QuotientGroup.mk' K)
  have hker : prodHom.ker = H ⊓ K := by
    ext g
    simp [prodHom, MonoidHom.mem_ker, Prod.ext_iff, QuotientGroup.eq_one_iff]
  have : Finite (G ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
  have : Finite (G ⧸ K) := Subgroup.finite_quotient_of_finiteIndex
  have : Finite (G ⧸ prodHom.ker) :=
    Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange prodHom).toEquiv.symm
  have : Finite (G ⧸ (H ⊓ K)) := hker ▸ ‹Finite (G ⧸ prodHom.ker)›
  exact ⟨Subgroup.index_ne_zero_of_finite⟩

private def prefixInfSubgroup {G : Type*} [Group G] (M : ℕ → Subgroup G) : ℕ → Subgroup G
  | 0 => M 0
  | n + 1 => prefixInfSubgroup M n ⊓ M (n + 1)

private lemma prefixInfSubgroup_normal_and_finiteIndex {G : Type*} [Group G]
    {M : ℕ → Subgroup G} (hM_norm : ∀ k, (M k).Normal) (hM_fi : ∀ k, (M k).FiniteIndex) :
    ∀ n : ℕ, (prefixInfSubgroup M n).Normal ∧ (prefixInfSubgroup M n).FiniteIndex
  | 0 => ⟨hM_norm 0, hM_fi 0⟩
  | n + 1 =>
    let ih := prefixInfSubgroup_normal_and_finiteIndex hM_norm hM_fi n
    normal_and_finiteIndex_inf ih.1 ih.2 (hM_norm (n + 1)) (hM_fi (n + 1))

private lemma prefixInfSubgroup_antitone {G : Type*} [Group G] (M : ℕ → Subgroup G) :
    Antitone (prefixInfSubgroup M) := by
  intro m n hmn
  induction hmn with
  | refl => exact le_rfl
  | @step k _ ih => exact inf_le_left.trans ih

private lemma prefixInfSubgroup_le_self {G : Type*} [Group G] (M : ℕ → Subgroup G) :
    ∀ k : ℕ, prefixInfSubgroup M k ≤ M k
  | 0 => le_rfl
  | _ + 1 => inf_le_right

/-- Counterexample showing that the trivial subgroup $\{1\}$ does not have finite index in
$\mathbb{F}_2 = \mathrm{FreeGroup}(\mathrm{Fin}\ 2)$, explaining why the residual filtration in
 must decrease toward $\{1\}$ rather than start at $N_0 = \{1\}$. -/
theorem not_finiteIndex_bot_freeGroup_fin_two :
    ¬ (⊥ : Subgroup (FreeGroup (Fin 2))).FiniteIndex := by
  intro hfi
  have hinf : Infinite (FreeGroup (Fin 2)) :=
    Infinite.of_injective (fun n : ℕ ↦ (FreeGroup.of (0 : Fin 2)) ^ n) fun m n h ↦ by
      have hlen := congrArg (List.length ∘ FreeGroup.toWord) h
      simpa using hlen
  exact hfi.index_ne_zero (Subgroup.index_bot.trans (@Nat.card_eq_zero_of_infinite _ hinf))

/-- If $N : \mathbb{N} \to \mathrm{Subgroup}(\mathbb{F}_2)$ is a monotone sequence of subgroups
with trivial intersection $\bigcap_{n \in \mathbb{N}} N_n = \{1\}$, then $N_0 = \{1\}$ and $N_0$
does not have finite index in $\mathbb{F}_2$. -/
theorem not_finiteIndex_of_monotone_iInf_eq_bot
    {N : ℕ → Subgroup (FreeGroup (Fin 2))} (hN_mono : Monotone N) (hN_inf : ⨅ n, N n = ⊥) :
    N 0 = ⊥ ∧ ¬ (N 0).FiniteIndex := by
  have hN0 : N 0 = ⊥ :=
    le_bot_iff.mp ((le_iInf fun n ↦ hN_mono (Nat.zero_le n)).trans_eq hN_inf)
  exact ⟨hN0, hN0 ▸ not_finiteIndex_bot_freeGroup_fin_two⟩

/-- Existence of a decreasing residual filtration
$\mathbb{F}_2 \triangleright N_0 \triangleright N_1 \triangleright \cdots$ of finite-index normal
subgroups of $\mathbb{F}_2$ with trivial intersection $\bigcap_{n \in \mathbb{N}} N_n = \{1\}$. -/
theorem exists_residual_filtration_freeGroup_fin_two :
    ∃ N : ℕ → Subgroup (FreeGroup (Fin 2)),
      (∀ n, (N n).Normal) ∧ (∀ n, (N n).FiniteIndex) ∧ Antitone N ∧ (⨅ n, N n = ⊥) := by
  classical
  have hRF : Group.ResiduallyFinite (FreeGroup (Fin 2)) := IsFreeGroup.residuallyFinite _
  have hex : ∀ g : FreeGroup (Fin 2), g ≠ 1 →
      ∃ H : Subgroup (FreeGroup (Fin 2)), H.Normal ∧ H.FiniteIndex ∧ g ∉ H := by
    intro g hg
    by_contra! hall
    apply hg
    rw [Group.residuallyFinite_iff_forall_finiteIndexNormalSubgroup] at hRF
    exact hRF g fun H ↦ hall H.toSubgroup H.isNormal' H.isFiniteIndex'
  have hmk_surj : Function.Surjective (FreeGroup.mk : List (Fin 2 × Bool) → FreeGroup (Fin 2)) :=
    fun g ↦ FreeGroup.induction_on g ⟨[], rfl⟩ (fun i ↦ ⟨[(i, true)], rfl⟩)
      (fun i _ ↦ ⟨[(i, false)], rfl⟩) fun _ _ ⟨l₁, hl₁⟩ ⟨l₂, hl₂⟩ ↦
      ⟨l₁ ++ l₂, FreeGroup.mul_mk.symm.trans (congrArg₂ (· * ·) hl₁ hl₂)⟩
  have : Countable (FreeGroup (Fin 2)) := Function.Surjective.countable hmk_surj
  obtain ⟨enum, henum⟩ := exists_surjective_nat (FreeGroup (Fin 2))
  let M : ℕ → Subgroup (FreeGroup (Fin 2)) := fun k ↦
    if h : enum k ≠ 1 then Classical.choose (hex (enum k) h) else ⊤
  have hM_norm : ∀ k, (M k).Normal := fun k ↦ by
    dsimp [M]
    by_cases h : enum k ≠ 1
    · rw [dite_eq_left h]
      exact (Classical.choose_spec (hex (enum k) h)).1
    · rw [dite_eq_right h]
      infer_instance
  have hM_fi : ∀ k, (M k).FiniteIndex := fun k ↦ by
    dsimp [M]
    by_cases h : enum k ≠ 1
    · rw [dite_eq_left h]
      exact (Classical.choose_spec (hex (enum k) h)).2.1
    · rw [dite_eq_right h]
      infer_instance
  refine ⟨prefixInfSubgroup M,
    fun n ↦ (prefixInfSubgroup_normal_and_finiteIndex hM_norm hM_fi n).1,
    fun n ↦ (prefixInfSubgroup_normal_and_finiteIndex hM_norm hM_fi n).2,
    prefixInfSubgroup_antitone M, ?_⟩
  rw [eq_bot_iff]
  intro g hg
  rw [Subgroup.mem_bot]
  by_contra hg1
  obtain ⟨k, rfl⟩ := henum g
  have hg_notM : enum k ∉ M k := by
    have hM_eq : M k = Classical.choose (hex (enum k) hg1) := dite_eq_left hg1
    rw [hM_eq]
    exact (Classical.choose_spec (hex (enum k) hg1)).2.2
  have hg_memN : enum k ∈ prefixInfSubgroup M k := Subgroup.mem_iInf.mp hg k
  exact hg_notM (prefixInfSubgroup_le_self M k hg_memN)

end FreeGroupFiltration

/-! ### 2. Residual quotient sequence $G_n = \mathbb{F}_2 / N_n$ (`eg:ceg to hig-roe`) -/

section ResidualQuotients

/-- The $n$-th residual quotient group $G_n = \mathbb{F}_2 / N_n$ associated to a sequence
$N : \mathbb{N} \to \mathrm{Subgroup}(\mathbb{F}_2)$ of normal subgroups. -/
abbrev ResidualQuotientGroup (N : ℕ → Subgroup (FreeGroup (Fin 2))) (n : ℕ) :=
  FreeGroup (Fin 2) ⧸ N n

/-- The canonical image $S_n = \{a N_n, b N_n\} \subseteq G_n$ of `freeGroupTwoGens` in the
$n$-th residual quotient $G_n = \mathbb{F}_2 / N_n$. -/
@[expose] def residualQuotientGens (N : ℕ → Subgroup (FreeGroup (Fin 2))) (n : ℕ) :
    Set (ResidualQuotientGroup N n) :=
  QuotientGroup.mk '' freeGroupTwoGens

/-- Definitional unfolding of `residualQuotientGens`. -/
lemma residualQuotientGens_def (N : ℕ → Subgroup (FreeGroup (Fin 2))) (n : ℕ) :
    residualQuotientGens N n = QuotientGroup.mk '' freeGroupTwoGens := rfl

/-- Membership criterion for `residualQuotientGens`. -/
@[simp, grind =] lemma mem_residualQuotientGens_iff {N : ℕ → Subgroup (FreeGroup (Fin 2))}
    {n : ℕ} {q : ResidualQuotientGroup N n} :
    q ∈ residualQuotientGens N n ↔
      q = QuotientGroup.mk (FreeGroup.of 0) ∨ q = QuotientGroup.mk (FreeGroup.of 1) := by
  simp [residualQuotientGens_def, freeGroupTwoGens_def]

/-- Each quotient generating set $S_n = \{a N_n, b N_n\}$ is finite. -/
theorem finite_residualQuotientGens (N : ℕ → Subgroup (FreeGroup (Fin 2))) (n : ℕ) :
    (residualQuotientGens N n).Finite :=
  finite_freeGroupTwoGens.image _

/-- Each quotient generating set $S_n = \{a N_n, b N_n\}$ has cardinality at most $2$. -/
theorem ncard_residualQuotientGens_le (N : ℕ → Subgroup (FreeGroup (Fin 2))) (n : ℕ) :
    (residualQuotientGens N n).ncard ≤ 2 :=
  (Set.ncard_image_le finite_freeGroupTwoGens).trans ncard_freeGroupTwoGens_le

/-- Each quotient generating set $S_n = \{a N_n, b N_n\}$ generates $G_n = \mathbb{F}_2 / N_n$. -/
instance fact_closure_residualQuotientGens (N : ℕ → Subgroup (FreeGroup (Fin 2)))
    [∀ n, (N n).Normal] (n : ℕ) :
    Fact (Subgroup.closure (residualQuotientGens N n) = ⊤) := by
  refine ⟨?_⟩
  have himg : QuotientGroup.mk '' freeGroupTwoGens =
      (QuotientGroup.mk' (N n)) '' freeGroupTwoGens := rfl
  rw [residualQuotientGens_def, himg, ← MonoidHom.map_closure,
    fact_closure_freeGroupTwoGens.out]
  exact Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective (N n))

private noncomputable def diracLp2 {X : Type*} (x₀ : X) : lp (fun _ : X ↦ ℂ) 2 := by
  classical
  exact lp.single 2 x₀ (1 : ℂ)

private lemma diracLp2_apply_self {X : Type*} (x₀ : X) :
    (diracLp2 x₀ : X → ℂ) x₀ = 1 := by
  classical
  change (lp.single 2 x₀ (1 : ℂ) : X → ℂ) x₀ = 1
  simp

private lemma diracLp2_apply_of_ne {X : Type*} {x₀ z : X} (hz : z ≠ x₀) :
    (diracLp2 x₀ : X → ℂ) z = 0 := by
  classical
  change (lp.single 2 x₀ (1 : ℂ) : X → ℂ) z = 0
  simp [hz]

private lemma norm_diracLp2 {X : Type*} (x₀ : X) : ‖diracLp2 x₀‖ = 1 := by
  classical
  change ‖lp.single (E := fun _ : X ↦ ℂ) 2 x₀ (1 : ℂ)‖ = 1
  rw [lp.norm_single (by simp), norm_one]

private lemma hasUniformL1HigsonRoe_dirac {I : Type*} {G : I → Type*} [∀ i, Group (G i)]
    (S : ∀ i, Set (G i)) [∀ i, Fact (Subgroup.closure (S i) = ⊤)] :
    HasUniformL1HigsonRoe S := by
  rw [hasUniformL1HigsonRoe_iff]
  intro ε hε
  refine ⟨1, zero_lt_one, fun _ _ ↦ diracLp2 (.ofGroup 1), fun i ↦
    ⟨fun _ ↦ ?_, hasVariation_iff.mpr fun _ _ _ ↦ ?_, fun _ ↦ ?_⟩⟩
  · rw [mem_lpUnitNonneg_iff]
    refine ⟨norm_diracLp2 _, fun z ↦ ?_⟩
    by_cases hz : z = WithWordDist.ofGroup (A := S i) 1
    · subst hz; rw [diracLp2_apply_self]; simp
    · rw [diracLp2_apply_of_ne hz]; simp
  · simp [hε.le]
  · let x₀ : WithWordDist (S i) := .ofGroup 1
    have hsupp : Function.support (diracLp2 x₀ : WithWordDist (S i) → ℂ) ⊆
        ({x₀} : Finset _) := fun z hz ↦ by
      rw [Finset.coe_singleton, Set.mem_singleton_iff]
      by_contra hne
      exact hz (diracLp2_apply_of_ne hne)
    have hmem1 : Memℓp (diracLp2 x₀ : WithWordDist (S i) → ℂ) 1 :=
      memℓp_one_of_support_finite _ ((Finset.finite_toSet _).subset hsupp)
    refine ⟨hmem1, ?_⟩
    rw [norm_toLp_one, tsum_eq_sum (s := ({x₀} : Finset _)) fun z hz ↦ by
      have hne : z ≠ x₀ := by simpa using hz
      rw [diracLp2_apply_of_ne hne, norm_zero]]
    simp [x₀, diracLp2_apply_self]

/-- Constant Dirac maps $\xi_n(x) = \delta_{1_{G_n}} \in \ell^2(G_n)_{1,+} \cap \ell^1(G_n)$
have $(0, 1)$-variation (hence $(\varepsilon, 1)$-variation for all $\varepsilon > 0$) and
$\|\xi_n(x)\|_1 = 1$, witnessing `HasUniformL1HigsonRoe (residualQuotientGens N)`. -/
theorem hasUniformL1HigsonRoe_residualQuotient (N : ℕ → Subgroup (FreeGroup (Fin 2)))
    [∀ n, (N n).Normal] :
    HasUniformL1HigsonRoe (residualQuotientGens N) :=
  hasUniformL1HigsonRoe_dirac (residualQuotientGens N)

end ResidualQuotients

/-! ### 3. Ball lifting and negative resolution of `UniformL1HigsonRoeQuestion` -/

section CounterexampleProof

private lemma exists_index_disjoint_of_antitone_iInf_eq_bot {G : Type*} [Group G]
    {N : ℕ → Subgroup G} (hN_anti : Antitone N) (hN_inf : ⨅ n, N n = ⊥)
    {K : Set G} (hK_fin : K.Finite) (hK_one : ∀ g ∈ K, g ≠ 1) :
    ∃ n : ℕ, ∀ g ∈ K, g ∉ N n := by
  classical
  have hex : ∀ g : G, g ≠ 1 → ∃ m : ℕ, g ∉ N m := fun g hg1 ↦ by
    by_contra! hall
    have hmem : g ∈ ⨅ m, N m := Subgroup.mem_iInf.mpr hall
    rw [hN_inf, Subgroup.mem_bot] at hmem
    exact hg1 hmem
  choose m hm using hex
  let n : ℕ := hK_fin.toFinset.sup fun g ↦ if hg : g ≠ 1 then m g hg else 0
  refine ⟨n, fun g hgK hgN ↦ ?_⟩
  have hg1 : g ≠ 1 := hK_one g hgK
  have hle : m g hg1 ≤ n := by
    have h1 := Finset.le_sup (f := fun x ↦ if hx : x ≠ 1 then m x hx else 0)
      (hK_fin.mem_toFinset.mpr hgK)
    rwa [dite_eq_left hg1] at h1
  exact hm g hg1 (hN_anti hle hgN)

private lemma symmUnit_image_hom {G H : Type*} [Group G] [Group H] (φ : G →* H) (S : Set G) :
    symmUnit (φ '' S) = φ '' symmUnit S := by
  ext y
  simp only [mem_symmUnit_iff, Set.mem_image]
  constructor
  · rintro (⟨s, hs, rfl⟩ | ⟨s, hs, hinv⟩ | rfl)
    · exact ⟨s, Or.inl hs, rfl⟩
    · exact ⟨s⁻¹, Or.inr (Or.inl (by simpa using hs)), by rw [map_inv, hinv, inv_inv]⟩
    · exact ⟨1, Or.inr (Or.inr rfl), map_one φ⟩
  · rintro ⟨g, hgS | hginv | rfl, rfl⟩
    · exact Or.inl ⟨g, hgS, rfl⟩
    · exact Or.inr (Or.inl ⟨g⁻¹, hginv, map_inv φ g⟩)
    · exact Or.inr (Or.inr (map_one φ))

private lemma symmUnit_image_hom_pow {G H : Type*} [Group G] [Group H] (φ : G →* H) (S : Set G) :
    ∀ k : ℕ, symmUnit (φ '' S) ^ k = φ '' (symmUnit S ^ k)
  | 0 => by
    rw [pow_zero, pow_zero]
    ext y
    simp only [Set.mem_one, Set.mem_image]
    exact ⟨fun hy ↦ ⟨1, rfl, hy ▸ map_one φ⟩, fun ⟨_, hx, hy⟩ ↦ hy ▸ hx ▸ map_one φ⟩
  | k + 1 => by
    rw [pow_succ, pow_succ, symmUnit_image_hom_pow φ S k, symmUnit_image_hom φ S]
    ext y
    simp only [Set.mem_mul, Set.mem_image]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨a * b, ⟨a, ha, b, hb, rfl⟩, map_mul φ a b⟩
    · rintro ⟨g, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      exact ⟨φ a, ⟨a, ha, rfl⟩, φ b, ⟨b, hb, rfl⟩, (map_mul φ a b).symm⟩

private lemma exists_lift_wordLength_le_of_wordLength_le
    {N : ℕ → Subgroup (FreeGroup (Fin 2))} [∀ n, (N n).Normal] (n : ℕ)
    {q : ResidualQuotientGroup N n} {k : ℕ}
    (hq : wordLength (residualQuotientGens N n) q ≤ k) :
    ∃ g : FreeGroup (Fin 2), wordLength freeGroupTwoGens g ≤ k ∧ QuotientGroup.mk g = q := by
  have hmem : q ∈ symmUnit (residualQuotientGens N n) ^ k :=
    mem_symmUnit_pow_of_wordLength_le
      ((fact_closure_residualQuotientGens N n).out ▸ Subgroup.mem_top q) hq
  have himg : residualQuotientGens N n = (QuotientGroup.mk' (N n)) '' freeGroupTwoGens := rfl
  rw [himg, symmUnit_image_hom_pow] at hmem
  obtain ⟨g, hg, hgq⟩ := hmem
  exact ⟨g, wordLength_le_of_mem_symmUnit_pow hg, hgq⟩

private lemma wordLength_image_mulEquiv {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) (S : Set G) (g : G) :
    wordLength (e '' S) (e g) = wordLength S g := by
  have himg : (e '' S) = (e : G →* H) '' S := rfl
  have hpow : ∀ k : ℕ, g ∈ symmUnit S ^ k ↔ e g ∈ symmUnit (e '' S) ^ k := fun k ↦ by
    rw [himg, symmUnit_image_hom_pow (e : G →* H) S k]
    exact ⟨fun hg ↦ ⟨g, hg, rfl⟩, fun ⟨g', hg', hgg'⟩ ↦ e.injective hgg' ▸ hg'⟩
  by_cases hg : g ∈ Subgroup.closure S
  · have heg : e g ∈ Subgroup.closure (e '' S) := by
      rw [himg, ← MonoidHom.map_closure]
      exact ⟨g, hg, rfl⟩
    refine le_antisymm ?_ ?_
    · exact wordLength_le_of_mem_symmUnit_pow
        ((hpow (wordLength S g)).mp (mem_symmUnit_pow_wordLength_of_mem_closure hg))
    · exact wordLength_le_of_mem_symmUnit_pow
        ((hpow (wordLength (e '' S) (e g))).mpr (mem_symmUnit_pow_wordLength_of_mem_closure heg))
  · have heg : e g ∉ Subgroup.closure (e '' S) := by
      rw [himg, ← MonoidHom.map_closure]
      rintro ⟨g', hg', hgg'⟩
      exact hg (e.injective hgg' ▸ hg')
    have h1 : wordLength S g = 0 := by
      rw [wordLength_def]
      exact Monoid.setWordLength_eq_zero_of_notMem_closure
        (by rwa [← SetLike.mem_coe, submonoid_closure_symmUnit_eq_subgroup_closure])
    have h2 : wordLength (e '' S) (e g) = 0 := by
      rw [wordLength_def]
      exact Monoid.setWordLength_eq_zero_of_notMem_closure
        (by rwa [← SetLike.mem_coe, submonoid_closure_symmUnit_eq_subgroup_closure])
    rw [h1, h2]

/-- If $N : \mathbb{N} \to \mathrm{Subgroup}(\mathbb{F}_2)$ is an antitone sequence of normal
subgroups with trivial intersection $\bigcap_{n \in \mathbb{N}} N_n = \{1\}$, then the quotient
family $\{(G_n, S_n)\}_{n \in \mathbb{N}}$ is not uniformly amenable. -/
theorem not_isUniformlyAmenableFamily_residualQuotient
    {N : ℕ → Subgroup (FreeGroup (Fin 2))} (hN_norm : ∀ n, (N n).Normal)
    (hN_anti : Antitone N) (hN_inf : ⨅ n, N n = ⊥) :
    ¬ IsUniformlyAmenableFamily (residualQuotientGens N) := by
  classical
  have := hN_norm
  intro hUA
  have h2pos : 0 < (2 : ℝ≥0∞).toReal := by simp
  have hAmen : IsWordMetricAmenable freeGroupTwoGens := by
    rw [isWordMetricAmenable_iff_exists_lpUnitNonneg finite_freeGroupTwoGens]
    intro ε hε
    obtain ⟨D, hD, f, hf⟩ := isUniformlyAmenableFamily_iff_lpUnitNonneg.mp hUA ε hε
    let R : ℕ := ⌊D⌋₊ + 1
    let B : Set (FreeGroup (Fin 2)) := {g : FreeGroup (Fin 2) | wordLength freeGroupTwoGens g ≤ R}
    have hB_fin : B.Finite :=
      finite_setOf_wordLength_le fact_closure_freeGroupTwoGens.out finite_freeGroupTwoGens R
    let K : Set (FreeGroup (Fin 2)) := {g : FreeGroup (Fin 2) | g ∈ B⁻¹ * B ∧ g ≠ 1}
    have hK_fin : K.Finite := (hB_fin.inv.mul hB_fin).subset fun _ hg ↦ hg.1
    obtain ⟨n, hnK⟩ :=
      exists_index_disjoint_of_antitone_iInf_eq_bot hN_anti hN_inf hK_fin fun _ hg ↦ hg.2
    obtain ⟨hfn_unit, hfn_var, hfn_supp⟩ := hf n
    have hB_inj : Set.InjOn
        (QuotientGroup.mk : FreeGroup (Fin 2) → ResidualQuotientGroup N n) B := by
      intro g₁ hg₁ g₂ hg₂ heq
      have hmemN : g₁⁻¹ * g₂ ∈ N n := QuotientGroup.eq.mp heq
      by_contra hne
      have hmul1 : g₁⁻¹ * g₂ ≠ 1 := fun h1 ↦ hne (inv_mul_eq_one.mp h1)
      have hg₁_inv : g₁⁻¹ ∈ B⁻¹ := by rwa [Set.mem_inv, inv_inv]
      have hmulB : g₁⁻¹ * g₂ ∈ B⁻¹ * B := ⟨g₁⁻¹, hg₁_inv, g₂, hg₂, rfl⟩
      exact hnK (g₁⁻¹ * g₂) ⟨hmulB, hmul1⟩ hmemN
    have hsupp_lift : ∀ q ∈ Function.support (f n : ResidualQuotientGroup N n → ℂ),
        ∃ g ∈ B, QuotientGroup.mk g = q := by
      intro q hq
      have hdist : wordDist (residualQuotientGens N n) 1 q ≤ D := hfn_supp hq
      rw [wordDist_def, inv_one, one_mul] at hdist
      obtain ⟨g, hglen, hgq⟩ :=
        exists_lift_wordLength_le_of_wordLength_le n (Nat.le_floor hdist)
      exact ⟨g, hglen.trans (Nat.le_succ _), hgq⟩
    let φLift : FreeGroup (Fin 2) → ℂ := fun g ↦
      if g ∈ B then (f n : ResidualQuotientGroup N n → ℂ) (QuotientGroup.mk g) else 0
    have hφ_supp_sub : Function.support φLift ⊆ B := fun g hg ↦ by
      by_contra hgB
      exact hg (ite_eq_right hgB)
    have hφ_fin : (Function.support φLift).Finite := hB_fin.subset hφ_supp_sub
    have hφ_mem : Memℓp φLift 2 := (memℓp_zero hφ_fin).of_exponent_ge bot_le
    let f_lift : lp (fun _ : FreeGroup (Fin 2) ↦ ℂ) 2 := toLp φLift hφ_mem
    have hnorm_sq : ‖f_lift‖ ^ (2 : ℝ≥0∞).toReal = 1 := by
      rw [lp.norm_rpow_eq_tsum h2pos]
      have hterm : (fun g : FreeGroup (Fin 2) ↦ ‖(f_lift : FreeGroup (Fin 2) → ℂ) g‖ ^
          (2 : ℝ≥0∞).toReal) = fun g : FreeGroup (Fin 2) ↦ ‖φLift g‖ ^ (2 : ℝ≥0∞).toReal := rfl
      rw [hterm]
      let ι : ↑(Function.support fun q : ResidualQuotientGroup N n ↦
          ‖(f n : ResidualQuotientGroup N n → ℂ) q‖ ^ (2 : ℝ≥0∞).toReal) →
          FreeGroup (Fin 2) := fun q ↦ Classical.choose (hsupp_lift q.1 (by
        have hq0 := q.2
        rw [Function.mem_support] at hq0 ⊢
        intro hzero
        apply hq0
        simp [hzero]))
      have hι_spec : ∀ q : ↑(Function.support fun q : ResidualQuotientGroup N n ↦
          ‖(f n : ResidualQuotientGroup N n → ℂ) q‖ ^ (2 : ℝ≥0∞).toReal),
          ι q ∈ B ∧ QuotientGroup.mk (ι q) = q.1 := fun q ↦
        Classical.choose_spec (hsupp_lift q.1 (by
          have hq0 := q.2
          rw [Function.mem_support] at hq0 ⊢
          intro hzero
          apply hq0
          simp [hzero]))
      have hι_inj : Function.Injective ι := fun q₁ q₂ heq ↦ by
        apply Subtype.ext
        rw [← (hι_spec q₁).2, ← (hι_spec q₂).2, heq]
      have hsupp_range : Function.support (fun g : FreeGroup (Fin 2) ↦
          ‖φLift g‖ ^ (2 : ℝ≥0∞).toReal) ⊆ Set.range ι := by
        intro g hg
        rw [Function.mem_support] at hg
        have hφg : φLift g ≠ 0 := fun h0 ↦ hg (by simp [h0])
        have hgB : g ∈ B := hφ_supp_sub (Function.mem_support.mpr hφg)
        have hfn_ne : (f n : ResidualQuotientGroup N n → ℂ) (QuotientGroup.mk g) ≠ 0 := by
          simpa [φLift, hgB] using hφg
        have hq_mem : QuotientGroup.mk g ∈ Function.support (fun q : ResidualQuotientGroup N n ↦
            ‖(f n : ResidualQuotientGroup N n → ℂ) q‖ ^ (2 : ℝ≥0∞).toReal) := by
          rw [Function.mem_support]
          have hnorm_pos : 0 < ‖(f n : ResidualQuotientGroup N n → ℂ) (QuotientGroup.mk g)‖ :=
            norm_pos_iff.mpr hfn_ne
          exact (Real.rpow_pos_of_pos hnorm_pos _).ne'
        refine ⟨⟨QuotientGroup.mk g, hq_mem⟩, ?_⟩
        exact hB_inj (hι_spec _).1 hgB (hι_spec _).2
      have htsum_eq : ∑' g : FreeGroup (Fin 2), ‖φLift g‖ ^ (2 : ℝ≥0∞).toReal =
          ∑' q : ResidualQuotientGroup N n,
            ‖(f n : ResidualQuotientGroup N n → ℂ) q‖ ^ (2 : ℝ≥0∞).toReal := by
        refine tsum_eq_tsum_of_ne_zero_bij ι hι_inj hsupp_range fun q ↦ ?_
        simp only [φLift, (hι_spec q).1, ↓reduceIte, (hι_spec q).2]
      rw [htsum_eq, ← lp.norm_rpow_eq_tsum h2pos, norm_eq_one_of_mem_lpUnitNonneg hfn_unit,
        ENNReal.toReal_ofNat, Real.rpow_two, one_pow]
    have hnorm_one : ‖f_lift‖ = 1 := by
      rw [ENNReal.toReal_ofNat, Real.rpow_two] at hnorm_sq
      exact (sq_eq_one_iff.mp hnorm_sq).resolve_right (by linarith [norm_nonneg f_lift])
    refine ⟨f_lift, mem_lpUnitNonneg_iff.mpr ⟨hnorm_one, fun g ↦ ?_⟩, fun s hs ↦ ?_, hφ_fin⟩
    · dsimp [f_lift, φLift]
      split_ifs with hgB
      · exact hfn_unit.2 _
      · simp
    · refine lp.norm_le_of_tsum_le h2pos hε.le ?_
      let qs : ResidualQuotientGroup N n := QuotientGroup.mk s
      have hqs_mem : qs ∈ residualQuotientGens N n := ⟨s, hs, rfl⟩
      have hs_len : wordLength freeGroupTwoGens s ≤ 1 := wordLength_le_one_of_mem hs
      let Δ₁ : FreeGroup (Fin 2) → ℂ := fun g ↦ φLift g - φLift (g * s)
      let Δ₂ : ResidualQuotientGroup N n → ℂ := fun q ↦
        (f n : ResidualQuotientGroup N n → ℂ) q -
          (f n : ResidualQuotientGroup N n → ℂ) (q * qs)
      have hΔ_both : ∀ g : FreeGroup (Fin 2), Δ₁ g ≠ 0 →
          g ∈ B ∧ g * s ∈ B ∧ Δ₁ g = Δ₂ (QuotientGroup.mk g) := by
        intro g hgΔ
        have hor : φLift g ≠ 0 ∨ φLift (g * s) ≠ 0 := by
          by_contra! hboth
          exact hgΔ (by simp [Δ₁, hboth.1, hboth.2])
        have hbothB : g ∈ B ∧ g * s ∈ B := by
          rcases hor with h1 | h2
          · have hgB : g ∈ B := hφ_supp_sub (Function.mem_support.mpr h1)
            have hfn_ne : (f n : ResidualQuotientGroup N n → ℂ) (QuotientGroup.mk g) ≠ 0 := by
              simpa [φLift, hgB] using h1
            have hdist : wordDist (residualQuotientGens N n) 1 (QuotientGroup.mk g) ≤ D :=
              hfn_supp (Function.mem_support.mpr hfn_ne)
            rw [wordDist_def, inv_one, one_mul] at hdist
            obtain ⟨g'', hg''_len, hg''q⟩ :=
              exists_lift_wordLength_le_of_wordLength_le n (Nat.le_floor hdist)
            have hg''_eq : g'' = g :=
              hB_inj (hg''_len.trans (Nat.le_succ _)) hgB hg''q
            have hgs_len : wordLength freeGroupTwoGens (g * s) ≤ R := by
              calc
                wordLength freeGroupTwoGens (g * s)
                    ≤ wordLength freeGroupTwoGens g + wordLength freeGroupTwoGens s :=
                  wordLength_mul_le fact_closure_freeGroupTwoGens.out g s
                _ ≤ ⌊D⌋₊ + 1 := Nat.add_le_add (hg''_eq ▸ hg''_len) hs_len
            exact ⟨hgB, hgs_len⟩
          · have hgsB : g * s ∈ B := hφ_supp_sub (Function.mem_support.mpr h2)
            have hfn_ne :
                (f n : ResidualQuotientGroup N n → ℂ) (QuotientGroup.mk (g * s)) ≠ 0 := by
              simpa [φLift, hgsB] using h2
            have hdist : wordDist (residualQuotientGens N n) 1 (QuotientGroup.mk (g * s)) ≤ D :=
              hfn_supp (Function.mem_support.mpr hfn_ne)
            rw [wordDist_def, inv_one, one_mul] at hdist
            obtain ⟨g'', hg''_len, hg''q⟩ :=
              exists_lift_wordLength_le_of_wordLength_le n (Nat.le_floor hdist)
            have hg''_eq : g'' = g * s :=
              hB_inj (hg''_len.trans (Nat.le_succ _)) hgsB hg''q
            have hg_len : wordLength freeGroupTwoGens g ≤ R := by
              calc
                wordLength freeGroupTwoGens g
                    = wordLength freeGroupTwoGens ((g * s) * s⁻¹) := by simp
                _ ≤ wordLength freeGroupTwoGens (g * s) + wordLength freeGroupTwoGens s⁻¹ :=
                  wordLength_mul_le fact_closure_freeGroupTwoGens.out (g * s) s⁻¹
                _ = wordLength freeGroupTwoGens (g * s) + wordLength freeGroupTwoGens s := by
                  rw [wordLength_inv]
                _ ≤ ⌊D⌋₊ + 1 := Nat.add_le_add (hg''_eq ▸ hg''_len) hs_len
            exact ⟨hg_len, hgsB⟩
        refine ⟨hbothB.1, hbothB.2, ?_⟩
        simp only [Δ₁, Δ₂, φLift, hbothB.1, hbothB.2, ↓reduceIte, QuotientGroup.mk_mul, qs]
      have hsuppΔ₁_sub : Function.support Δ₁ ⊆ B := fun g hg ↦ (hΔ_both g hg).1
      have hsuppΔ₁_fin : (Function.support Δ₁).Finite := hB_fin.subset hsuppΔ₁_sub
      let F₁ : Finset (FreeGroup (Fin 2)) := hsuppΔ₁_fin.toFinset
      have hF₁_inj : Set.InjOn
          (QuotientGroup.mk : FreeGroup (Fin 2) → ResidualQuotientGroup N n) (F₁ : Set _) :=
        hB_inj.mono fun g hg ↦ hsuppΔ₁_sub (hsuppΔ₁_fin.mem_toFinset.mp hg)
      have hterm₁ : (fun g : FreeGroup (Fin 2) ↦
          ‖(f_lift - rightTranslateLp 2 s f_lift) g‖ ^ (2 : ℝ≥0∞).toReal) =
          fun g : FreeGroup (Fin 2) ↦ ‖Δ₁ g‖ ^ (2 : ℝ≥0∞).toReal := by
        ext g
        change ‖(f_lift : FreeGroup (Fin 2) → ℂ) g -
            (rightTranslateLp 2 s f_lift : FreeGroup (Fin 2) → ℂ) g‖ ^ (2 : ℝ≥0∞).toReal = _
        simp [f_lift, Δ₁, rightTranslateLp_apply]
      rw [hterm₁, tsum_eq_sum (s := F₁) fun g hgF₁ ↦ by
        have hnot : g ∉ Function.support Δ₁ := fun h ↦ hgF₁ (hsuppΔ₁_fin.mem_toFinset.mpr h)
        rw [Function.notMem_support] at hnot
        simp [hnot]]
      have hsum_eq : ∑ g ∈ F₁, ‖Δ₁ g‖ ^ (2 : ℝ≥0∞).toReal =
          ∑ q ∈ F₁.image (QuotientGroup.mk : FreeGroup (Fin 2) → ResidualQuotientGroup N n),
            ‖Δ₂ q‖ ^ (2 : ℝ≥0∞).toReal := by
        rw [Finset.sum_image hF₁_inj]
        refine Finset.sum_congr rfl fun g hgF₁ ↦ ?_
        have hg_supp : g ∈ Function.support Δ₁ := hsuppΔ₁_fin.mem_toFinset.mp hgF₁
        rw [(hΔ_both g hg_supp).2.2]
      rw [hsum_eq]
      have hΔ₂_mem : Memℓp Δ₂ 2 := by
        have heq : Δ₂ = (f n - rightTranslateLp 2 qs (f n) : ResidualQuotientGroup N n → ℂ) := by
          ext q; simp [Δ₂, rightTranslateLp_apply]
        rw [heq]
        exact (f n - rightTranslateLp 2 qs (f n)).prop
      have hsumm₂ : Summable (fun q : ResidualQuotientGroup N n ↦ ‖Δ₂ q‖ ^ (2 : ℝ≥0∞).toReal) :=
        (memℓp_gen_iff h2pos).mp hΔ₂_mem
      calc
        ∑ q ∈ F₁.image (QuotientGroup.mk : FreeGroup (Fin 2) → ResidualQuotientGroup N n),
            ‖Δ₂ q‖ ^ (2 : ℝ≥0∞).toReal
            ≤ ∑' q : ResidualQuotientGroup N n, ‖Δ₂ q‖ ^ (2 : ℝ≥0∞).toReal :=
          sum_le_hasSum _ (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hsumm₂.hasSum
        _ = ‖f n - rightTranslateLp 2 qs (f n)‖ ^ (2 : ℝ≥0∞).toReal := by
          rw [lp.norm_rpow_eq_tsum h2pos]
          refine tsum_congr fun q ↦ ?_
          change _ = ‖(f n : ResidualQuotientGroup N n → ℂ) q -
              (rightTranslateLp 2 qs (f n) : ResidualQuotientGroup N n → ℂ) q‖ ^
            (2 : ℝ≥0∞).toReal
          simp [Δ₂, rightTranslateLp_apply]
        _ ≤ ε ^ (2 : ℝ≥0∞).toReal :=
          Real.rpow_le_rpow (norm_nonneg _) (hfn_var qs hqs_mem) h2pos.le
  have hFoel : TauCeti.HasFoelnerSets (FreeGroup (Fin 2)) := hAmen.hasFoelnerSets
  let : TopologicalSpace (FreeGroup (Fin 2)) := ⊥
  have : DiscreteTopology (FreeGroup (Fin 2)) := ⟨rfl⟩
  exact TauCeti.not_amenable_freeGroup (TauCeti.amenable_iff_hasFoelnerSets.mpr hFoel)

/-- If $N : \mathbb{N} \to \mathrm{Subgroup}(\mathbb{F}_2)$ is a decreasing sequence of
finite-index normal subgroups with trivial intersection $\bigcap_{n \in \mathbb{N}} N_n = \{1\}$,
then the word-metric family $\{G_n = \mathbb{F}_2 / N_n\}_{n \in \mathbb{N}}$ does not have
uniform Property A. -/
theorem not_hasUniformPropertyA_residualQuotient
    {N : ℕ → Subgroup (FreeGroup (Fin 2))} (hN_norm : ∀ n, (N n).Normal)
    (hN_fi : ∀ n, (N n).FiniteIndex) (hN_anti : Antitone N) (hN_inf : ⨅ n, N n = ⊥) :
    ¬ HasUniformPropertyA (fun n ↦ WithWordDist (residualQuotientGens N n)) := by
  have := hN_norm
  have := hN_fi
  intro hPA
  have hFoel_n : ∀ n : ℕ, TauCeti.HasFoelnerSets (ResidualQuotientGroup N n) := fun n ↦ by
    have : Finite (ResidualQuotientGroup N n) := Subgroup.finite_quotient_of_finiteIndex
    let : TopologicalSpace (ResidualQuotientGroup N n) := ⊥
    have : DiscreteTopology (ResidualQuotientGroup N n) := ⟨rfl⟩
    exact TauCeti.amenable_iff_hasFoelnerSets.mp TauCeti.Amenable.of_finite
  apply not_isUniformlyAmenableFamily_residualQuotient hN_norm hN_anti hN_inf
  rw [isUniformlyAmenableFamily_iff_lpUnitNonneg]
  intro ε hε
  obtain ⟨D, hD, ξ, hξ⟩ :=
    (hasUniformPropertyA_withWordDist_iff_one_variation.mp hPA) ε hε
  have hex : ∀ n : ℕ, ∃ fn : lp (fun _ : ResidualQuotientGroup N n ↦ ℂ) 2,
      fn ∈ lpUnitNonneg (ResidualQuotientGroup N n) 2 ∧
      (∀ q ∈ residualQuotientGens N n, ‖fn - rightTranslateLp 2 q fn‖ ≤ ε) ∧
      Function.support (fn : ResidualQuotientGroup N n → ℂ) ⊆
        {γ : ResidualQuotientGroup N n | wordDist (residualQuotientGens N n) 1 γ ≤ D} :=
    fun n ↦
      (exists_ball_hulanickiReiter_iff_higsonRoe_of_hasFoelnerSets
        (finite_residualQuotientGens N n) (hFoel_n n) hε hD).mpr ⟨ξ n, hξ n⟩
  choose f hf using hex
  exact ⟨D, hD, f, hf⟩

/-- Negative answer to the uniform $\ell^1$-bounded Higson–Roe question
(`UniformL1HigsonRoeQuestion.{u, v}`) across arbitrary universe levels `u` and `v`. -/
theorem not_uniformL1HigsonRoeQuestion.{u, v} : ¬ UniformL1HigsonRoeQuestion.{u, v} := by
  intro hQ
  obtain ⟨N, hN_norm, hN_fi, hN_anti, hN_inf⟩ := exists_residual_filtration_freeGroup_fin_two
  have := hN_norm
  have := hN_fi
  let I : Type u := ULift.{u} ℕ
  let G : I → Type v := fun i ↦ ULift.{v} (ResidualQuotientGroup N i.down)
  let eG : ∀ i : I, ResidualQuotientGroup N i.down ≃* G i := fun _ ↦ MulEquiv.ulift.symm
  let S : ∀ i : I, Set (G i) := fun i ↦ eG i '' residualQuotientGens N i.down
  have hS_fin : ∀ i : I, (S i).Finite := fun i ↦
    (finite_residualQuotientGens N i.down).image (eG i)
  have hS_gen : ∀ i : I, Fact (Subgroup.closure (S i) = ⊤) := fun i ↦ by
    refine ⟨?_⟩
    have himg : S i = (eG i : ResidualQuotientGroup N i.down →* G i) ''
        residualQuotientGens N i.down := rfl
    rw [himg, ← MonoidHom.map_closure, (fact_closure_residualQuotientGens N i.down).out]
    exact Subgroup.map_top_of_surjective _ (eG i).surjective
  have := hS_gen
  let φW : ∀ i : I, WithWordDist (residualQuotientGens N i.down) ≃ WithWordDist (S i) := fun i ↦
    { toFun := fun x ↦ .ofGroup (eG i x.toGroup)
      invFun := fun y ↦ .ofGroup ((eG i).symm y.toGroup)
      left_inv := fun x ↦ by ext; simp
      right_inv := fun y ↦ by ext; simp }
  have hφW_dist : ∀ (i : I) (x y : WithWordDist (residualQuotientGens N i.down)),
      dist (φW i x) (φW i y) = dist x y := fun i x y ↦ by
    rw [dist_withWordDist, dist_withWordDist, wordDist_def, wordDist_def]
    simp only [φW, Equiv.coe_fn_mk]
    have hmul : (eG i x.toGroup)⁻¹ * eG i y.toGroup = eG i (x.toGroup⁻¹ * y.toGroup) := by
      rw [map_mul, map_inv]
    rw [hmul, wordLength_image_mulEquiv (eG i)]
  have hL1 : HasUniformL1HigsonRoe S := by
    rw [hasUniformL1HigsonRoe_iff]
    intro ε hε
    obtain ⟨M, hM, ξ, hξ⟩ :=
      hasUniformL1HigsonRoe_iff.mp (hasUniformL1HigsonRoe_residualQuotient N) ε hε
    refine ⟨M, hM, fun i x ↦ congrEquiv 2 (φW i) (ξ i.down ((φW i).symm x)), fun i ↦ ?_⟩
    obtain ⟨hunit, hvar, h1⟩ := hξ i.down
    refine ⟨fun x ↦ (mem_lpUnitNonneg_congrEquiv_iff (φW i)).mpr (hunit _),
      hasVariation_iff.mpr fun x y hxy ↦ ?_, fun x ↦ ?_⟩
    · rw [dist_eq_norm, ← (congrEquiv 2 (φW i)).symm.norm_map, map_sub,
        LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.symm_apply_apply,
        ← dist_eq_norm]
      refine hvar ((φW i).symm x) ((φW i).symm y) ?_
      rw [← hφW_dist i, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact hxy
    · obtain ⟨hm1, hnorm1⟩ := h1 ((φW i).symm x)
      have h1pos : 0 < (1 : ℝ≥0∞).toReal := by simp
      have hmem1' : Memℓp ((congrEquiv 2 (φW i) (ξ i.down ((φW i).symm x)) :
          WithWordDist (S i) → ℂ)) 1 := by
        rw [memℓp_gen_iff h1pos]
        exact (φW i).symm.summable_iff.mpr ((memℓp_gen_iff h1pos).mp hm1)
      refine ⟨hmem1', ?_⟩
      have heq_sum : ∑' z : WithWordDist (S i),
          ‖(congrEquiv 2 (φW i) (ξ i.down ((φW i).symm x)) : WithWordDist (S i) → ℂ) z‖ =
          ∑' w : WithWordDist (residualQuotientGens N i.down),
            ‖(ξ i.down ((φW i).symm x) :
              WithWordDist (residualQuotientGens N i.down) → ℂ) w‖ :=
        (φW i).symm.tsum_eq fun w ↦
          ‖(ξ i.down ((φW i).symm x) :
            WithWordDist (residualQuotientGens N i.down) → ℂ) w‖
      calc
        ‖toLp ((congrEquiv 2 (φW i) (ξ i.down ((φW i).symm x)) : WithWordDist (S i) → ℂ))
            hmem1'‖
            = ∑' z : WithWordDist (S i),
                ‖(congrEquiv 2 (φW i) (ξ i.down ((φW i).symm x)) :
                  WithWordDist (S i) → ℂ) z‖ :=
          norm_toLp_one hmem1'
        _ = ∑' w : WithWordDist (residualQuotientGens N i.down),
              ‖(ξ i.down ((φW i).symm x) :
                WithWordDist (residualQuotientGens N i.down) → ℂ) w‖ := heq_sum
        _ = ‖toLp (ξ i.down ((φW i).symm x) :
              WithWordDist (residualQuotientGens N i.down) → ℂ) hm1‖ :=
          (norm_toLp_one hm1).symm
        _ ≤ M := hnorm1
  have hPA_ulift : HasUniformPropertyA (fun i ↦ WithWordDist (S i)) :=
    hQ I G S hS_fin hL1
  apply not_hasUniformPropertyA_residualQuotient hN_norm hN_fi hN_anti hN_inf
  rw [hasUniformPropertyA_iff] at hPA_ulift ⊢
  intro ε hε R hR
  obtain ⟨D, hD, ξ, hξ⟩ := hPA_ulift ε hε R hR
  refine ⟨D, hD, fun n x ↦ congrEquiv 2 (φW ⟨n⟩).symm (ξ ⟨n⟩ (φW ⟨n⟩ x)), fun n ↦ ?_⟩
  obtain ⟨hunit, hvar, hsupp⟩ := hξ ⟨n⟩
  refine ⟨fun x ↦ (mem_lpUnitNonneg_congrEquiv_iff (φW ⟨n⟩).symm).mpr (hunit _),
    hasVariation_iff.mpr fun x y hxy ↦ ?_, fun x ↦ ?_⟩
  · rw [dist_eq_norm, ← (congrEquiv 2 (φW ⟨n⟩).symm).symm.norm_map, map_sub,
      LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.symm_apply_apply, ← dist_eq_norm]
    refine hvar (φW ⟨n⟩ x) (φW ⟨n⟩ y) ?_
    rwa [hφW_dist ⟨n⟩]
  · rw [support_congrEquiv]
    rintro _ ⟨y, hy, rfl⟩
    rw [Metric.mem_closedBall, ← hφW_dist ⟨n⟩, Equiv.apply_symm_apply]
    exact hsupp (φW ⟨n⟩ x) hy

/-- Remark after Example : Question  already
fails over the singleton index set `Unit` whenever $(G, S)$ is a finitely generated group whose
word-metric space lacks Yu's Property A, since the constant Dirac family
`fun _ _ ↦ diracLp2 (.ofGroup 1)` witnesses `HasUniformL1HigsonRoe (fun _ : Unit ↦ S)` while
`HasUniformPropertyA (fun _ : Unit ↦ WithWordDist S)` would imply `HasPropertyA (WithWordDist S)`.
-/
theorem not_uniformL1HigsonRoeQuestion_of_not_hasPropertyA
    {G : Type*} [Group G] {S : Set G} [Fact (Subgroup.closure S = ⊤)]
    (hS : S.Finite) (hPA : ¬ HasPropertyA (WithWordDist S)) :
    HasUniformL1HigsonRoe (fun _ : Unit ↦ S) ∧
      ¬ HasUniformPropertyA (fun _ : Unit ↦ WithWordDist S) := by
  refine ⟨hasUniformL1HigsonRoe_dirac (fun _ : Unit ↦ S), fun hUPA ↦ hPA ?_⟩
  rw [hasPropertyA_iff_exists_higsonRoe (hasBoundedGeometry_withWordDist hS)]
  intro ε hε R hR
  obtain ⟨D, hD, ξ, hξ⟩ := hasUniformPropertyA_iff.mp hUPA ε hε R hR
  obtain ⟨hunit, hvar, hsupp⟩ := hξ ()
  exact ⟨ξ (), D, hD, hunit, hvar, hsupp⟩

private lemma exists_propertyA_witness_of_hasPropertyA {G : Type*} [Group G] {S : Set G}
    [hgen : Fact (Subgroup.closure S = ⊤)] (hS : S.Finite) (K : Finset G)
    (hK : (K : Set G) ⊆ S) (hPA : HasPropertyA (WithWordDist S)) :
    ∃ (S_ball : Finset G) (η : G → G → ℝ),
      (∀ x z : G, 0 ≤ η x z) ∧
      (∀ x : G, Function.support (η x) ⊆ (fun s ↦ x * s) '' (S_ball : Set G)) ∧
      (∀ x : G, ∑ᶠ z : G, η x z = 1) ∧
      ∀ (x : G) {k : G}, k ∈ K → ∑ᶠ z : G, |η (x * k) z - η x z| < 1 / ((5 : ℝ) + 1) := by
  classical
  let ε : ℝ := 1 / ((5 : ℝ) + 1)
  have hε_pos : 0 < ε := by positivity
  obtain ⟨ξ, D, hD_pos, hξ_unit, hξ_var, hξ_supp⟩ :=
    (hasPropertyA_iff_exists_higsonRoe (hasBoundedGeometry_withWordDist hS)).mp hPA
      (ε / 3) (by positivity) 1 zero_lt_one
  have hBD_fin : {g : G | wordLength S g ≤ ⌊D⌋₊}.Finite :=
    finite_setOf_wordLength_le hgen.out hS ⌊D⌋₊
  let S_ball : Finset G := hBD_fin.toFinset
  let η : G → G → ℝ := fun x z ↦ (((ξ (.ofGroup x)) (.ofGroup z)).re) ^ 2
  have hsupp_ball : ∀ y : G,
      Function.support (η y) ⊆ (fun s ↦ y * s) '' (S_ball : Set G) := by
    intro y z hz
    have hsupp_z : WithWordDist.ofGroup (A := S) z ∈
        Function.support (ξ (.ofGroup y) : WithWordDist S → ℂ) := by
      rw [Function.mem_support] at hz ⊢
      intro h0; apply hz
      change (((ξ (.ofGroup y)) (.ofGroup z)).re) ^ 2 = 0
      rw [h0]; simp
    have hdist : dist (WithWordDist.ofGroup (A := S) z)
        (WithWordDist.ofGroup (A := S) y) ≤ D := hξ_supp (.ofGroup y) hsupp_z
    rw [dist_comm, dist_withWordDist, wordDist_def] at hdist
    exact ⟨y⁻¹ * z, hBD_fin.mem_toFinset.mpr (Nat.le_floor hdist), by simp⟩
  let eW : G ≃ WithWordDist S :=
    { toFun := WithWordDist.ofGroup, invFun := WithWordDist.toGroup,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  refine ⟨S_ball, η, fun _ _ ↦ sq_nonneg _, hsupp_ball, fun x ↦ ?_, fun x k hk ↦ ?_⟩
  · let Fx : Finset G := S_ball.image (x * ·)
    have hFx_sub : Function.support (η x) ⊆ (Fx : Set G) := by
      intro z hz
      obtain ⟨s, hs, rfl⟩ := hsupp_ball x hz
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨s, hs, rfl⟩)
    rw [finsum_eq_sum_of_support_subset _ hFx_sub]
    have hsum_tsum : ∑ z ∈ Fx, η x z = ∑' z : G, η x z :=
      (tsum_eq_sum fun z hz ↦ by
        by_contra hne
        exact hz (hFx_sub (Function.mem_support.mpr hne))).symm
    rw [hsum_tsum]
    have htsum_eq : ∑' z : G, η x z =
        ∑' w : WithWordDist S, (((ξ (.ofGroup x)) w).re) ^ 2 :=
      eW.tsum_eq fun w ↦ (((ξ (.ofGroup x)) w).re) ^ 2
    exact htsum_eq.trans (tsum_re_sq_of_mem_lpUnitNonneg (hξ_unit (.ofGroup x)))
  · obtain ⟨hsumm, htsum⟩ :=
      summable_and_tsum_abs_re_sq_sub_le (hξ_unit (.ofGroup (x * k))) (hξ_unit (.ofGroup x))
    let Ux : Finset G := S_ball.image (x * ·) ∪ S_ball.image ((x * k) * ·)
    have hUx_sub :
        Function.support (fun z : G ↦ |η (x * k) z - η x z|) ⊆ (Ux : Set G) := by
      intro z hz
      rw [Function.mem_support] at hz
      have hor : η (x * k) z ≠ 0 ∨ η x z ≠ 0 := by
        by_contra! hboth; exact hz (by simp [hboth.1, hboth.2])
      rw [Finset.mem_coe, Finset.mem_union]
      rcases hor with h1 | h2
      · obtain ⟨s, hs, rfl⟩ := hsupp_ball (x * k) h1
        exact Or.inr (Finset.mem_image.mpr ⟨s, hs, rfl⟩)
      · obtain ⟨s, hs, rfl⟩ := hsupp_ball x h2
        exact Or.inl (Finset.mem_image.mpr ⟨s, hs, rfl⟩)
    rw [finsum_eq_sum_of_support_subset _ hUx_sub]
    have hsum_tsum : ∑ z ∈ Ux, |η (x * k) z - η x z| = ∑' z : G, |η (x * k) z - η x z| :=
      (tsum_eq_sum fun z hz ↦ by
        by_contra hne
        exact hz (hUx_sub (Function.mem_support.mpr hne))).symm
    rw [hsum_tsum]
    have htsum_eq : ∑' z : G, |η (x * k) z - η x z| =
        ∑' w : WithWordDist S,
          |(((ξ (.ofGroup (x * k))) w).re) ^ 2 - (((ξ (.ofGroup x)) w).re) ^ 2| :=
      eW.tsum_eq fun w ↦
        |(((ξ (.ofGroup (x * k))) w).re) ^ 2 - (((ξ (.ofGroup x)) w).re) ^ 2|
    rw [htsum_eq]
    have hdist_xk : dist (WithWordDist.ofGroup (A := S) (x * k))
        (WithWordDist.ofGroup (A := S) x) ≤ 1 := by
      rw [dist_withWordDist, wordDist_def]
      simp only [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one, wordLength_inv]
      exact_mod_cast wordLength_le_one_of_mem (hK (Finset.mem_coe.mpr hk))
    have hvar_xk : ‖ξ (.ofGroup (x * k)) - ξ (.ofGroup x)‖ ≤ ε / 3 := by
      simpa [dist_eq_norm] using hasVariation_iff.mp hξ_var _ _ hdist_xk
    calc
      ∑' w : WithWordDist S,
          |(((ξ (.ofGroup (x * k))) w).re) ^ 2 - (((ξ (.ofGroup x)) w).re) ^ 2|
          ≤ 2 * ‖ξ (.ofGroup (x * k)) - ξ (.ofGroup x)‖ := htsum
      _ ≤ 2 * (ε / 3) := mul_le_mul_of_nonneg_left hvar_xk (by positivity)
      _ < 1 / ((5 : ℝ) + 1) := by dsimp [ε]; linarith

private lemma osajda_exists_not_hasPropertyA :
    ∃ (S₀ : Set Group.OsajdaGroup) (_ : Fact (Subgroup.closure S₀ = ⊤)),
      S₀.Finite ∧ ¬ HasPropertyA (WithWordDist S₀) := by
  obtain ⟨T, hT, hT_fin⟩ := Group.fg_iff.mp Group.osajdaGroup_fg
  let S₀ : Set Group.OsajdaGroup := T ∪ (Group.osajdaGeneratorSet : Set Group.OsajdaGroup)
  have hS₀_fin : S₀.Finite := hT_fin.union Group.osajdaGeneratorSet.finite_toSet
  have hgen₀ : Fact (Subgroup.closure S₀ = ⊤) :=
    ⟨eq_top_iff.mpr (hT ▸ Subgroup.closure_mono Set.subset_union_left)⟩
  refine ⟨S₀, hgen₀, hS₀_fin, fun hPA ↦ Group.osajdaGroup_not_propertyA_witness ?_⟩
  exact exists_propertyA_witness_of_hasPropertyA hS₀_fin Group.osajdaGeneratorSet
    Set.subset_union_right hPA

/-- Unconditional existence of a finitely generated group `(G, S)` in any universe `v` whose
word-metric space `Group.WithWordDist S` lacks Yu's Property A, constructed from
`Group.OsajdaGroup` and `Group.osajdaGroup_not_propertyA_witness`. -/
theorem exists_fg_not_hasPropertyA.{v} :
    ∃ (G : Type v) (_ : Group G) (S : Set G) (_ : Fact (Subgroup.closure S = ⊤)),
      S.Finite ∧ ¬ HasPropertyA (WithWordDist S) := by
  obtain ⟨S₀, hgen₀, hS₀_fin, hnotPA₀⟩ := osajda_exists_not_hasPropertyA
  let Gv : Type v := ULift.{v} Group.OsajdaGroup
  let eG : Group.OsajdaGroup ≃* Gv := MulEquiv.ulift.symm
  let Sv : Set Gv := eG '' S₀
  have hSv_fin : Sv.Finite := hS₀_fin.image eG
  have hgen_v : Fact (Subgroup.closure Sv = ⊤) := by
    refine ⟨?_⟩
    have himg : Sv = (eG : Group.OsajdaGroup →* Gv) '' S₀ := rfl
    rw [himg, ← MonoidHom.map_closure, hgen₀.out]
    exact Subgroup.map_top_of_surjective _ eG.surjective
  let φW : WithWordDist S₀ ≃ WithWordDist Sv :=
    { toFun := fun x ↦ .ofGroup (eG x.toGroup)
      invFun := fun y ↦ .ofGroup (eG.symm y.toGroup)
      left_inv := fun x ↦ by ext; simp
      right_inv := fun y ↦ by ext; simp }
  have hφW_dist : ∀ x y : WithWordDist S₀, dist (φW x) (φW y) = dist x y := fun x y ↦ by
    rw [dist_withWordDist, dist_withWordDist, wordDist_def, wordDist_def]
    simp only [φW, Equiv.coe_fn_mk]
    have hmul : (eG x.toGroup)⁻¹ * eG y.toGroup = eG (x.toGroup⁻¹ * y.toGroup) := by
      rw [map_mul, map_inv]
    rw [hmul, wordLength_image_mulEquiv eG]
  refine ⟨Gv, inferInstance, Sv, hgen_v, hSv_fin, fun hPAv ↦ hnotPA₀ ?_⟩
  rw [hasPropertyA_iff_exists_higsonRoe (hasBoundedGeometry_withWordDist hS₀_fin)]
  intro ε hε R hR
  obtain ⟨ξ, D, hD, hunit, hvar, hsupp⟩ :=
    (hasPropertyA_iff_exists_higsonRoe (hasBoundedGeometry_withWordDist hSv_fin)).mp hPAv ε hε R hR
  refine ⟨fun x ↦ congrEquiv 2 φW.symm (ξ (φW x)), D, hD,
    fun x ↦ (mem_lpUnitNonneg_congrEquiv_iff φW.symm).mpr (hunit _),
    hasVariation_iff.mpr fun x y hxy ↦ ?_, fun x ↦ ?_⟩
  · rw [dist_eq_norm, ← (congrEquiv 2 φW.symm).symm.norm_map, map_sub,
      LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.symm_apply_apply, ← dist_eq_norm]
    exact hvar (φW x) (φW y) (by rwa [hφW_dist])
  · rw [support_congrEquiv]
    rintro _ ⟨y, hy, rfl⟩
    rw [Metric.mem_closedBall, ← hφW_dist, Equiv.apply_symm_apply]
    exact hsupp (φW x) hy

/-- Remark after Example : Question  already
fails when restricted to finite nonempty index sets `I` (such as `PUnit`), in every universe pair
`u, v`. -/
theorem not_uniformL1HigsonRoeQuestion_finite.{u, v} :
    ¬ (∀ (I : Type u) [Finite I] [Nonempty I] (G : I → Type v) [∀ i, Group (G i)]
      (S : ∀ i, Set (G i)) [∀ i, Fact (Subgroup.closure (S i) = ⊤)],
      (∀ i, (S i).Finite) → HasUniformL1HigsonRoe S →
        HasUniformPropertyA (fun i ↦ WithWordDist (S i))) := by
  intro hQ
  obtain ⟨G₀, _, S₀, hgen₀, hS₀, hnotPA⟩ := exists_fg_not_hasPropertyA.{v}
  let I : Type u := PUnit.{u + 1}
  have hL1 : HasUniformL1HigsonRoe (fun _ : I ↦ S₀) :=
    hasUniformL1HigsonRoe_dirac (fun _ : I ↦ S₀)
  have hUPA : HasUniformPropertyA (fun _ : I ↦ WithWordDist S₀) :=
    hQ I (fun _ ↦ G₀) (fun _ ↦ S₀) (fun _ ↦ hS₀) hL1
  apply hnotPA
  rw [hasPropertyA_iff_exists_higsonRoe (hasBoundedGeometry_withWordDist hS₀)]
  intro ε hε R hR
  obtain ⟨D, hD, ξ, hξ⟩ := hasUniformPropertyA_iff.mp hUPA ε hε R hR
  obtain ⟨hunit, hvar, hsupp⟩ := hξ PUnit.unit
  exact ⟨ξ PUnit.unit, D, hD, hunit, hvar, hsupp⟩

/-- Unconditional singleton-index witness for Question  failing over
`I = Unit`, instantiating `not_uniformL1HigsonRoeQuestion_of_not_hasPropertyA` via
`exists_fg_not_hasPropertyA`. -/
theorem not_uniformL1HigsonRoeQuestion_singleton :
    ∃ (G : Type) (_ : Group G) (S : Set G) (_ : Fact (Subgroup.closure S = ⊤)),
      S.Finite ∧ HasUniformL1HigsonRoe (fun _ : Unit ↦ S) ∧
      ¬ HasUniformPropertyA (fun _ : Unit ↦ WithWordDist S) := by
  obtain ⟨G, _, S, hgen, hS, hnotPA⟩ := exists_fg_not_hasPropertyA.{0}
  obtain ⟨h1, h2⟩ := not_uniformL1HigsonRoeQuestion_of_not_hasPropertyA hS hnotPA
  exact ⟨G, inferInstance, S, hgen, hS, h1, h2⟩

end CounterexampleProof

end Papers.arxiv_2208_04755

end
