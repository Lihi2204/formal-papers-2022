module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Beard, A. Stefan, R. Viator, A. Welters,
   "Effective operators and their variational principles for discrete electrical network
   problems", arXiv:2210.05761, https://arxiv.org/abs/2210.05761, DOI:
   https://doi.org/10.1063/5.0130429. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_05761.DirichletToNeumann
public import Papers.arxiv_2210_05761.FiniteNetwork
public import Papers.arxiv_2210_05761.GeneralizedBanachiewiczHodge
public import Papers.arxiv_2210_05761.RelaxedZProblem

/-!
# Effective Conductivity, Effective Resistance, and DtN Map Representation

Subsection VI.C of Beard, Stefan, Viator Jr., and Welters (2023), *"Effective operators and their
variational principles for discrete electrical network problems"* (`arXiv:2210.05761`),
formalized under standard Lean axioms on `Graph α β`, `Graph.Orientation`, and `EuclideanSpace 𝕜`:

* **Effective conductivity and resistance**: `IsNetEffectiveConductivity`,
  `netEffectiveResistanceFromCond`, `netEffectiveConductivity`, `netEffectiveResistance`.
* **Dipole orthogonal triple**: `dipoleU`, `dipoleE`, `dipoleJ`, `dipoleU_eq_span_euclidDeltaVec`,
  `dipoleJ_eq_span_euclidDeltaVec`, `dipoleE_eq_orthogonal_inf`, `isOrthogonalTriple_dipole`,
  `starProjection_dipoleU`, `starProjection_dipoleJ`, `starProjection_dipoleE`.
* **Dipole `Z`-problem & representation**: `dipoleEffectiveOp`, `exists_dipoleZSolution`,
  `isDipoleZSolution_iff`, `existsUnique_dipoleEffectiveOp`, `smul_one_eq_dipoleEffectiveOp`,
  `isNetEffectiveConductivity_netEffectiveConductivity`, `existsUnique_netEffectiveConductivity`,
  `netEffectiveConductivity_nonneg`, connectedness corollaries, two-edge example, and rank-one DtN
  formula (`dtnMap_apply_of_coe_eq_pair`, `dtnMap_dipoleBoundary_apply`).

## Source correspondence

Cites `aipsamp.tex` (`arXiv:2210.05761`): `\label{DefEffCondEffRes}`, Example
(`aipsamp.tex:2340-2342`), and `aipsamp.tex:2353`.

## Formalization Notes

* **Example (`aipsamp.tex:2341`, `arXiv:2210.05761`)**: On $P_G = \{p_1, p_2, p_3\}$ and
  $E_G = \{e_1, e_2\}$, the printed endpoints $(e_1)_- = p_1, (e_1)_+ = p_2, (e_2)_- = p_2,
  (e_2)_+ = p_2$ make $e_2$ a self-loop at $p_2$ and leave $p_3$ isolated, so $G$ is neither
  loopless (`not_loopless_printedExampleGraph`) nor connected (`not_connected_printedExampleGraph`,
  `componentCount_printedExampleGraph_ne_one`). Replacing $(e_2)_+ = p_2$ with $(e_2)_+ = p_3$
  gives the loopless connected path `repairedExampleGraph`, where $\sigma = \chi_{e_2} I \ge 0$
  satisfies $\sigma_{\mathrm{eff}}(p_1, p_2) = 0$ (`repairedExample_effectiveConductivity_eq_zero`),
  yielding the intended counterexample to `\label{cor:EffConductivityAndConnectedness}`(a)'s
  converse.
-/

public section
noncomputable section
namespace Papers.arxiv_2210_05761
open ContinuousLinearMap Graph Submodule
open scoped ComplexOrder ContinuousLinearMap ENNReal Graph InnerProduct InnerProductSpace
universe u v

/-! ### Section 1: Effective Conductivity and Effective Resistance -/
section DefEffectiveConductivity
variable {α : Type u} {β : Type v} {𝕜 : Type*} [RCLike 𝕜] {G : Graph α β}

/-- Effective conductivity specification: $j = \sigma_{\mathrm{eff}}(u(p) - u(q))$ whenever
$K_\sigma u = j(\delta_p - \delta_q)$. -/
def IsNetEffectiveConductivity [Fintype V(G)] [Fintype E(G)] (o : G.Orientation)
    (σ : EuclideanSpace 𝕜 E(G) →L[𝕜] EuclideanSpace 𝕜 E(G)) (p q : V(G)) (σ_eff : 𝕜) : Prop :=
  ∀ (j : 𝕜) (u : EuclideanSpace 𝕜 V(G)),
    kirchhoffOp o σ u = j • (euclidDeltaVec 𝕜 p - euclidDeltaVec 𝕜 q) → j = σ_eff * (u p - u q)

theorem isNetEffectiveConductivity_def [Fintype V(G)] [Fintype E(G)] (o : G.Orientation)
    (σ : EuclideanSpace 𝕜 E(G) →L[𝕜] EuclideanSpace 𝕜 E(G)) (p q : V(G)) (σ_eff : 𝕜) :
    IsNetEffectiveConductivity o σ p q σ_eff = (∀ (j : 𝕜) (u : EuclideanSpace 𝕜 V(G)),
      kirchhoffOp o σ u = j • (euclidDeltaVec 𝕜 p - euclidDeltaVec 𝕜 q) →
        j = σ_eff * (u p - u q)) := by rw [IsNetEffectiveConductivity]

@[simp, grind =] theorem isNetEffectiveConductivity_iff [Fintype V(G)] [Fintype E(G)]
    (o : G.Orientation) (σ : EuclideanSpace 𝕜 E(G) →L[𝕜] EuclideanSpace 𝕜 E(G))
    (p q : V(G)) (σ_eff : 𝕜) :
    IsNetEffectiveConductivity o σ p q σ_eff ↔ ∀ (j : 𝕜) (u : EuclideanSpace 𝕜 V(G)),
      kirchhoffOp o σ u = j • (euclidDeltaVec 𝕜 p - euclidDeltaVec 𝕜 q) →
        j = σ_eff * (u p - u q) := by rw [IsNetEffectiveConductivity]

/-- Effective resistance $r_{\mathrm{eff}} = \sigma_{\mathrm{eff}}^{-1} \in \mathrm{WithTop}\;
\mathbb{K}$ with $r_{\mathrm{eff}} = \top$ when $\sigma_{\mathrm{eff}} = 0$. -/
def netEffectiveResistanceFromCond (σ_eff : 𝕜) : WithTop 𝕜 :=
  let _ := Classical.propDecidable (σ_eff = 0); if σ_eff = 0 then ⊤ else ↑(σ_eff⁻¹)

theorem netEffectiveResistanceFromCond_def (σ_eff : 𝕜) : netEffectiveResistanceFromCond σ_eff =
    (let _ := Classical.propDecidable (σ_eff = 0); if σ_eff = 0 then ⊤ else ↑(σ_eff⁻¹)) := by
  rw [netEffectiveResistanceFromCond]

@[simp, grind =] theorem netEffectiveResistanceFromCond_zero :
    netEffectiveResistanceFromCond (0 : 𝕜) = ⊤ := by rw [netEffectiveResistanceFromCond_def]; simp
@[simp, grind =] theorem netEffectiveResistanceFromCond_of_ne_zero {σ_eff : 𝕜} (h : σ_eff ≠ 0) :
    netEffectiveResistanceFromCond σ_eff = ↑(σ_eff⁻¹) := by
  rw [netEffectiveResistanceFromCond_def]; simp [h]
@[simp] theorem netEffectiveResistanceFromCond_eq_top_iff {σ_eff : 𝕜} :
    netEffectiveResistanceFromCond σ_eff = ⊤ ↔ σ_eff = 0 := by
  by_cases h : σ_eff = 0 <;> simp [h]
end DefEffectiveConductivity

/-! ### Section 2: Dipole Orthogonal Triple Decomposition -/
section DipoleExplicitDefs
variable {α : Type u} {β : Type v} (𝕜 : Type*) [RCLike 𝕜] {G : Graph α β}

/-- Source-node subspace $\mathcal{U} = \{u : \forall x \ne p,\; u(x) = 0\}$. -/
def dipoleU (p : V(G)) : Submodule 𝕜 (EuclideanSpace 𝕜 V(G)) where
  carrier := {u | ∀ x : V(G), x ≠ p → u x = 0}
  add_mem' hu hv x hx := by rw [WithLp.ofLp_add, Pi.add_apply, hu x hx, hv x hx, add_zero]
  zero_mem' _ _ := rfl
  smul_mem' c _ hu x hx := by rw [WithLp.ofLp_smul, Pi.smul_apply, hu x hx, smul_zero]

/-- Two-node zero-potential subspace $\mathcal{E} = \{u : u(p) = 0 \wedge u(q) = 0\}$. -/
def dipoleE (p q : V(G)) : Submodule 𝕜 (EuclideanSpace 𝕜 V(G)) where
  carrier := {u | u p = 0 ∧ u q = 0}
  add_mem' hu hv := ⟨by simp [hu.1, hv.1], by simp [hu.2, hv.2]⟩
  zero_mem' := ⟨rfl, rfl⟩
  smul_mem' c _ hu := ⟨by simp [hu.1], by simp [hu.2]⟩

/-- Sink-node subspace $\mathcal{J} = \{u : \forall x \ne q,\; u(x) = 0\}$. -/
def dipoleJ (q : V(G)) : Submodule 𝕜 (EuclideanSpace 𝕜 V(G)) := dipoleU 𝕜 q

theorem dipoleU_def (p : V(G)) :
    (dipoleU 𝕜 p : Set (EuclideanSpace 𝕜 V(G))) = {u | ∀ x : V(G), x ≠ p → u x = 0} := by
  rw [dipoleU]; rfl
theorem dipoleE_def (p q : V(G)) :
    (dipoleE 𝕜 p q : Set (EuclideanSpace 𝕜 V(G))) = {u | u p = 0 ∧ u q = 0} := by rw [dipoleE]; rfl
theorem dipoleJ_def (q : V(G)) :
    (dipoleJ 𝕜 q : Set (EuclideanSpace 𝕜 V(G))) = {u | ∀ x : V(G), x ≠ q → u x = 0} := by
  rw [dipoleJ, dipoleU_def]
end DipoleExplicitDefs

section DipoleHodgeDecomposition
variable {α : Type u} {β : Type v} {𝕜 : Type*} [RCLike 𝕜] {G : Graph α β}

@[simp, grind =] theorem mem_dipoleU_iff {p : V(G)} {u : EuclideanSpace 𝕜 V(G)} :
    u ∈ dipoleU 𝕜 p ↔ ∀ x : V(G), x ≠ p → u x = 0 := by rw [← SetLike.mem_coe, dipoleU_def]; rfl
@[simp, grind =] theorem mem_dipoleE_iff {p q : V(G)} {u : EuclideanSpace 𝕜 V(G)} :
    u ∈ dipoleE 𝕜 p q ↔ u p = 0 ∧ u q = 0 := by rw [← SetLike.mem_coe, dipoleE_def]; rfl
@[simp, grind =] theorem mem_dipoleJ_iff {q : V(G)} {u : EuclideanSpace 𝕜 V(G)} :
    u ∈ dipoleJ 𝕜 q ↔ ∀ x : V(G), x ≠ q → u x = 0 := by rw [← SetLike.mem_coe, dipoleJ_def]; rfl
theorem euclidDeltaVec_mem_dipoleU (p : V(G)) : euclidDeltaVec 𝕜 p ∈ dipoleU 𝕜 p :=
  mem_dipoleU_iff.mpr fun _ hx ↦ euclidDeltaVec_apply_of_ne 𝕜 hx
theorem euclidDeltaVec_mem_dipoleJ (q : V(G)) : euclidDeltaVec 𝕜 q ∈ dipoleJ 𝕜 q :=
  mem_dipoleJ_iff.mpr fun _ hx ↦ euclidDeltaVec_apply_of_ne 𝕜 hx

private lemma eq_apply_smul_euclidDeltaVec_of_mem_dipoleU {p : V(G)} {u : EuclideanSpace 𝕜 V(G)}
    (hu : u ∈ dipoleU 𝕜 p) : u = u p • euclidDeltaVec 𝕜 p := by
  ext x; rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  by_cases hx : x = p
  · subst hx; rw [euclidDeltaVec_apply_self, mul_one]
  · rw [mem_dipoleU_iff.mp hu x hx, euclidDeltaVec_apply_of_ne 𝕜 hx, mul_zero]

variable (𝕜) in
/-- Span characterization $\mathcal{U} = \mathrm{span}\{\delta_p\}$. -/
theorem dipoleU_eq_span_euclidDeltaVec (p : V(G)) : dipoleU 𝕜 p = 𝕜 ∙ euclidDeltaVec 𝕜 p :=
  le_antisymm (fun u hu ↦ Submodule.mem_span_singleton.mpr
    ⟨u p, (eq_apply_smul_euclidDeltaVec_of_mem_dipoleU hu).symm⟩)
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (euclidDeltaVec_mem_dipoleU p)))

variable (𝕜) in
/-- Span characterization $\mathcal{J} = \mathrm{span}\{\delta_q\}$. -/
theorem dipoleJ_eq_span_euclidDeltaVec (q : V(G)) : dipoleJ 𝕜 q = 𝕜 ∙ euclidDeltaVec 𝕜 q := by
  rw [dipoleJ, dipoleU_eq_span_euclidDeltaVec]

variable [Fintype V(G)]
instance instInnerProductSpaceDipoleU (p : V(G)) : InnerProductSpace 𝕜 ↥(dipoleU 𝕜 p) :=
  @Submodule.innerProductSpace 𝕜 (EuclideanSpace 𝕜 V(G)) _
    (PiLp.normedAddCommGroup 2 fun _ ↦ 𝕜).toSeminormedAddCommGroup
    (PiLp.innerProductSpace fun _ ↦ 𝕜) (dipoleU 𝕜 p)
instance instInnerProductSpaceDipoleE (p q : V(G)) : InnerProductSpace 𝕜 ↥(dipoleE 𝕜 p q) :=
  @Submodule.innerProductSpace 𝕜 (EuclideanSpace 𝕜 V(G)) _
    (PiLp.normedAddCommGroup 2 fun _ ↦ 𝕜).toSeminormedAddCommGroup
    (PiLp.innerProductSpace fun _ ↦ 𝕜) (dipoleE 𝕜 p q)
instance instInnerProductSpaceDipoleJ (q : V(G)) : InnerProductSpace 𝕜 ↥(dipoleJ 𝕜 q) :=
  @Submodule.innerProductSpace 𝕜 (EuclideanSpace 𝕜 V(G)) _
    (PiLp.normedAddCommGroup 2 fun _ ↦ 𝕜).toSeminormedAddCommGroup
    (PiLp.innerProductSpace fun _ ↦ 𝕜) (dipoleJ 𝕜 q)
omit [Fintype V(G)] in
instance instCompleteSpaceDipoleU [Finite V(G)] (p : V(G)) : CompleteSpace ↥(dipoleU 𝕜 p) := by
  have _ := Fintype.ofFinite V(G)
  exact (Submodule.isClosed_of_finiteDimensional _).completeSpace_coe
omit [Fintype V(G)] in
instance instCompleteSpaceDipoleE [Finite V(G)] (p q : V(G)) :
    CompleteSpace ↥(dipoleE 𝕜 p q) := by
  have _ := Fintype.ofFinite V(G)
  exact (Submodule.isClosed_of_finiteDimensional _).completeSpace_coe
omit [Fintype V(G)] in
instance instCompleteSpaceDipoleJ [Finite V(G)] (q : V(G)) : CompleteSpace ↥(dipoleJ 𝕜 q) := by
  have _ := Fintype.ofFinite V(G)
  exact (Submodule.isClosed_of_finiteDimensional _).completeSpace_coe

variable (𝕜) in
/-- Orthogonal-complement intersection $\mathcal{E} = (\mathrm{span}\{\delta_p\})^\perp \cap
(\mathrm{span}\{\delta_q\})^\perp$. -/
theorem dipoleE_eq_orthogonal_inf (p q : V(G)) :
    dipoleE 𝕜 p q = (𝕜 ∙ euclidDeltaVec 𝕜 p)ᗮ ⊓ (𝕜 ∙ euclidDeltaVec 𝕜 q)ᗮ := by
  ext u; simp only [mem_dipoleE_iff, Submodule.mem_inf,
    Submodule.mem_orthogonal_singleton_iff_inner_right, inner_euclidDeltaVec_left]

private lemma euclidMulDiag_euclidDeltaVec_apply (p : V(G)) (u : EuclideanSpace 𝕜 V(G)) :
    euclidMulDiag (euclidDeltaVec 𝕜 p) u = u p • euclidDeltaVec 𝕜 p := by
  ext x; rw [euclidMulDiag_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  by_cases hx : x = p
  · subst hx; rw [euclidDeltaVec_apply_self, one_mul, mul_one]
  · rw [euclidDeltaVec_apply_of_ne 𝕜 hx, zero_mul, mul_zero]

private lemma adjoint_euclidMulDiag_euclidDeltaVec (p : V(G)) :
    (euclidMulDiag (euclidDeltaVec 𝕜 p))† = euclidMulDiag (euclidDeltaVec 𝕜 p) :=
  ContinuousLinearMap.ext fun u ↦ ext_inner_right 𝕜 fun v ↦ by
    rw [adjoint_inner_left, euclidMulDiag_euclidDeltaVec_apply, euclidMulDiag_euclidDeltaVec_apply,
      inner_smul_right, inner_smul_left, inner_euclidDeltaVec_right, inner_euclidDeltaVec_left,
      mul_comm]

private lemma range_euclidMulDiag_euclidDeltaVec (p : V(G)) :
    LinearMap.range (euclidMulDiag (euclidDeltaVec 𝕜 p)).toLinearMap = dipoleU 𝕜 p := by
  ext u; simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe,
    euclidMulDiag_euclidDeltaVec_apply]
  exact ⟨fun ⟨v, hv⟩ ↦ hv ▸ Submodule.smul_mem _ _ (euclidDeltaVec_mem_dipoleU p),
    fun hu ↦ ⟨u, (eq_apply_smul_euclidDeltaVec_of_mem_dipoleU hu).symm⟩⟩

private lemma ker_euclidMulDiag_euclidDeltaVec (p : V(G)) :
    LinearMap.ker (euclidMulDiag (euclidDeltaVec 𝕜 p)).toLinearMap =
      (𝕜 ∙ euclidDeltaVec 𝕜 p)ᗮ := by
  ext u; simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    euclidMulDiag_euclidDeltaVec_apply, Submodule.mem_orthogonal_singleton_iff_inner_right,
    inner_euclidDeltaVec_left]
  exact ⟨fun h ↦ by simpa using congr_fun (congrArg WithLp.ofLp h) p, fun h ↦ by rw [h, zero_smul]⟩

variable (𝕜) in
/-- Dipole orthogonal triple decomposition $\mathcal{F}(P_G, \mathbb{K}) =
\mathcal{U} \oplus^\perp \mathcal{E} \oplus^\perp \mathcal{J}$ for $p \ne q$, proved via the
abstract Hodge decomposition with $T = \delta_p I$ and $U = \delta_q I$. -/
theorem isOrthogonalTriple_dipole {p q : V(G)} (hpq : p ≠ q) :
    IsOrthogonalTriple (dipoleU 𝕜 p) (dipoleE 𝕜 p q) (dipoleJ 𝕜 q) := by
  set Tp := euclidMulDiag (euclidDeltaVec 𝕜 p); set Uq := euclidMulDiag (euclidDeltaVec 𝕜 q)
  have hTU : Tp ∘L Uq = 0 := by
    ext u x; rw [comp_apply, zero_apply, WithLp.ofLp_zero, Pi.zero_apply, euclidMulDiag_apply,
      euclidMulDiag_apply]
    by_cases hx : x = p
    · subst hx; rw [euclidDeltaVec_apply_of_ne 𝕜 hpq, zero_mul, mul_zero]
    · rw [euclidDeltaVec_apply_of_ne 𝕜 hx, zero_mul]
  have hranT : LinearMap.range (Tp†).toLinearMap = dipoleU 𝕜 p := by
    rw [adjoint_euclidMulDiag_euclidDeltaVec, range_euclidMulDiag_euclidDeltaVec]
  have hranU : LinearMap.range Uq.toLinearMap = dipoleJ 𝕜 q := by
    rw [range_euclidMulDiag_euclidDeltaVec, ← dipoleJ]
  have hkerL : LinearMap.ker (Tp† ∘L Tp + Uq ∘L Uq†).toLinearMap = dipoleE 𝕜 p q := by
    rw [ker_hodgeLaplacian, adjoint_euclidMulDiag_euclidDeltaVec q,
      ker_euclidMulDiag_euclidDeltaVec, ker_euclidMulDiag_euclidDeltaVec,
      ← dipoleE_eq_orthogonal_inf]
  obtain ⟨h1, h2, h3, htop⟩ := hodge_decomposition Uq Tp hTU
  rw [hranT, hkerL] at h1; rw [hranT, hranU] at h2; rw [hkerL, hranU] at h3
  rw [hranT, hkerL, hranU] at htop
  exact ⟨Submodule.isClosed_of_finiteDimensional _, Submodule.isClosed_of_finiteDimensional _,
    Submodule.isClosed_of_finiteDimensional _, h1, h2, h3, htop⟩

private lemma starProjection_congr {M N : Submodule 𝕜 (EuclideanSpace 𝕜 V(G))}
    [M.HasOrthogonalProjection] [N.HasOrthogonalProjection] (h : M = N) :
    M.starProjection = N.starProjection := by subst h; rfl

variable (𝕜) in
/-- Explicit orthogonal projection $\Gamma_0 = \delta_p I$ onto $\mathcal{U}$. -/
theorem starProjection_dipoleU (p : V(G)) :
    (dipoleU 𝕜 p).starProjection = euclidMulDiag (euclidDeltaVec 𝕜 p) := by
  ext u x; set w := u - u p • euclidDeltaVec 𝕜 p
  have hmem : u p • euclidDeltaVec 𝕜 p ∈ dipoleU 𝕜 p :=
    Submodule.smul_mem _ _ (euclidDeltaVec_mem_dipoleU p)
  have horth : w ∈ (dipoleU 𝕜 p)ᗮ := by
    rw [dipoleU_eq_span_euclidDeltaVec, Submodule.mem_orthogonal_singleton_iff_inner_right,
      inner_euclidDeltaVec_left]; simp [w]
  have heq : (dipoleU 𝕜 p)ᗮ.starProjection w = w := Submodule.starProjection_eq_self_iff.mpr horth
  rw [Submodule.starProjection_orthogonal', sub_apply, one_apply_eq_self] at heq
  have hproj : (dipoleU 𝕜 p).starProjection u = u p • euclidDeltaVec 𝕜 p := by
    conv_lhs => rw [(add_sub_cancel (u p • euclidDeltaVec 𝕜 p) u).symm]
    rw [map_add, Submodule.starProjection_eq_self_iff.mpr hmem, sub_eq_self.mp heq, add_zero]
  rw [hproj, ← euclidMulDiag_euclidDeltaVec_apply]

variable (𝕜) in
/-- Explicit orthogonal projection $\Gamma_2 = \delta_q I$ onto $\mathcal{J}$. -/
theorem starProjection_dipoleJ (q : V(G)) :
    (dipoleJ 𝕜 q).starProjection = euclidMulDiag (euclidDeltaVec 𝕜 q) := by
  rw [starProjection_congr (by rw [dipoleJ]), starProjection_dipoleU]

variable (𝕜) in
/-- Explicit orthogonal projection $\Gamma_1 = (1 - \delta_p - \delta_q) I$ onto $\mathcal{E}$. -/
theorem starProjection_dipoleE {p q : V(G)} (hpq : p ≠ q) :
    (dipoleE 𝕜 p q).starProjection =
      euclidMulDiag (euclidConstOne 𝕜 V(G) - euclidDeltaVec 𝕜 p - euclidDeltaVec 𝕜 q) := by
  have hsum := (isOrthogonalTriple_dipole 𝕜 hpq).orthoProj_sum_eq_one
  rw [IsOrthogonalTriple.orthoProj₀_def, IsOrthogonalTriple.orthoProj₁_def,
    IsOrthogonalTriple.orthoProj₂_def] at hsum
  have hE : (dipoleE 𝕜 p q).starProjection =
      1 - (dipoleU 𝕜 p).starProjection - (dipoleJ 𝕜 q).starProjection := by
    ext u x; have hu := congr_fun (congrArg WithLp.ofLp (DFunLike.congr_fun hsum u)) x
    simp only [add_apply, sub_apply, one_apply_eq_self, WithLp.ofLp_add, WithLp.ofLp_sub,
      Pi.add_apply, Pi.sub_apply] at hu ⊢; linear_combination hu
  rw [hE, starProjection_dipoleU, starProjection_dipoleJ]; ext u x
  simp only [sub_apply, one_apply_eq_self, WithLp.ofLp_sub, Pi.sub_apply, euclidMulDiag_apply,
    euclidConstOne_apply]; ring
end DipoleHodgeDecomposition

/-! ### Section 3: Dipole `Z`-Problem and Effective Operator -/
section DipoleZProblemDefs
variable {α : Type u} {β : Type v} {𝕜 : Type*} [RCLike 𝕜] {G : Graph α β}
  [Fintype V(G)] [Fintype E(G)] (o : G.Orientation)
  (σ : EuclideanSpace 𝕜 E(G) →L[𝕜] EuclideanSpace 𝕜 E(G)) {p q : V(G)} (hpq : p ≠ q)

/-- Effective operator $(K_\sigma)_* \in \mathcal{L}(\mathcal{U})$ of the dipole `Z`-problem. -/
def dipoleEffectiveOp : ↥(dipoleU 𝕜 p) →L[𝕜] ↥(dipoleU 𝕜 p) :=
  relaxedEffectiveOp (isOrthogonalTriple_dipole 𝕜 hpq) (kirchhoffOp o σ)

theorem dipoleEffectiveOp_def : dipoleEffectiveOp o σ hpq =
    relaxedEffectiveOp (isOrthogonalTriple_dipole 𝕜 hpq) (kirchhoffOp o σ) := by
  rw [dipoleEffectiveOp]

/-- Generalized Schur-complement formula $(K_\sigma)_* = (K_\sigma)_{00} -
(K_\sigma)_{01} (K_\sigma)_{11}^+ (K_\sigma)_{10}$. -/
theorem dipoleEffectiveOp_eq_sub : dipoleEffectiveOp o σ hpq =
    zBlock00 (isOrthogonalTriple_dipole 𝕜 hpq) (kirchhoffOp o σ) -
      zBlock01 (isOrthogonalTriple_dipole 𝕜 hpq) (kirchhoffOp o σ) ∘L
        pinv (zBlock11 (isOrthogonalTriple_dipole 𝕜 hpq) (kirchhoffOp o σ)) ∘L
        zBlock10 (isOrthogonalTriple_dipole 𝕜 hpq) (kirchhoffOp o σ) := by
  rw [dipoleEffectiveOp_def, relaxedEffectiveOp_eq_sub]

@[simp, grind =] theorem dipoleEffectiveOp_apply (v₀ : ↥(dipoleU 𝕜 p)) :
    dipoleEffectiveOp o σ hpq v₀ =
      zBlock00 (isOrthogonalTriple_dipole 𝕜 hpq) (kirchhoffOp o σ) v₀ -
        zBlock01 (isOrthogonalTriple_dipole 𝕜 hpq) (kirchhoffOp o σ)
          (pinv (zBlock11 (isOrthogonalTriple_dipole 𝕜 hpq) (kirchhoffOp o σ))
            (zBlock10 (isOrthogonalTriple_dipole 𝕜 hpq) (kirchhoffOp o σ) v₀)) := by
  rw [dipoleEffectiveOp_def, relaxedEffectiveOp_apply]
end DipoleZProblemDefs

section DipoleZProblemProps
variable {α : Type u} {β : Type v} {𝕜 : Type*} [RCLike 𝕜] {G : Graph α β}
  [Fintype V(G)] [Fintype E(G)] (o : G.Orientation)
  {σ : EuclideanSpace 𝕜 E(G) →L[𝕜] EuclideanSpace 𝕜 E(G)} {p q : V(G)}

/-- Solvability of the dipole `Z`-problem at every $v_0 \in \mathcal{U}$ under $0 \le \sigma$. -/
theorem exists_dipoleZSolution (hσ : 0 ≤ σ) (hpq : p ≠ q) (v₀ : ↥(dipoleU 𝕜 p)) :
    ∃ sol : ↥(dipoleU 𝕜 p) × ↥(dipoleE 𝕜 p q) × ↥(dipoleJ 𝕜 q),
      IsZSolution (isOrthogonalTriple_dipole 𝕜 hpq) (kirchhoffOp o σ) v₀ sol := by
  have hUL := zBlockUpperLeft_nonneg (isOrthogonalTriple_dipole 𝕜 hpq) (kirchhoffOp_nonneg o hσ)
  exact exists_zSolution_of_ker_le_ker (isOrthogonalTriple_dipole 𝕜 hpq)
    (isSelfAdjoint_zBlockUpperLeft_of_nonneg _ hUL)
    (ker_zBlock11_le_ker_zBlock01_of_zBlockUpperLeft_nonneg _ hUL) v₀

/-- Complete affine solution formulas for the dipole `Z`-problem under $0 \le \sigma$. -/
theorem isDipoleZSolution_iff (hσ : 0 ≤ σ) (hpq : p ≠ q) (v₀ ρ₀ : ↥(dipoleU 𝕜 p))
    (v : ↥(dipoleE 𝕜 p q)) (ρ : ↥(dipoleJ 𝕜 q)) :
    IsZSolution (isOrthogonalTriple_dipole 𝕜 hpq) (kirchhoffOp o σ) v₀ (ρ₀, v, ρ) ↔
      ρ₀ = dipoleEffectiveOp o σ hpq v₀ ∧
      (∃ κ ∈ LinearMap.ker
          (zBlock11 (isOrthogonalTriple_dipole 𝕜 hpq) (kirchhoffOp o σ)).toLinearMap,
        v = -pinv (zBlock11 (isOrthogonalTriple_dipole 𝕜 hpq) (kirchhoffOp o σ))
          (zBlock10 (isOrthogonalTriple_dipole 𝕜 hpq) (kirchhoffOp o σ) v₀) + κ) ∧
      ρ = zBlock20 (isOrthogonalTriple_dipole 𝕜 hpq) (kirchhoffOp o σ) v₀ +
        zBlock21 (isOrthogonalTriple_dipole 𝕜 hpq) (kirchhoffOp o σ) v := by
  have hUL := zBlockUpperLeft_nonneg (isOrthogonalTriple_dipole 𝕜 hpq) (kirchhoffOp_nonneg o hσ)
  rw [dipoleEffectiveOp_def]
  exact isZSolution_iff_relaxed (isOrthogonalTriple_dipole 𝕜 hpq)
    (isSelfAdjoint_zBlockUpperLeft_of_nonneg _ hUL)
    (ker_zBlock11_le_ker_zBlock01_of_zBlockUpperLeft_nonneg _ hUL) v₀ ρ₀ v ρ

theorem isEffectiveOp_dipoleEffectiveOp (hσ : 0 ≤ σ) (hpq : p ≠ q) :
    IsEffectiveOp (isOrthogonalTriple_dipole 𝕜 hpq) (kirchhoffOp o σ)
      (dipoleEffectiveOp o σ hpq) := by
  rw [dipoleEffectiveOp_def]
  exact (relaxedEffectiveOp_nonneg_and_le_of_nonneg _ (kirchhoffOp_nonneg o hσ)).1

/-- Existence and uniqueness of the dipole effective operator under $0 \le \sigma$. -/
theorem existsUnique_dipoleEffectiveOp (hσ : 0 ≤ σ) (hpq : p ≠ q) :
    ∃! K_star : ↥(dipoleU 𝕜 p) →L[𝕜] ↥(dipoleU 𝕜 p),
      IsEffectiveOp (isOrthogonalTriple_dipole 𝕜 hpq) (kirchhoffOp o σ) K_star := by
  have hUL := zBlockUpperLeft_nonneg (isOrthogonalTriple_dipole 𝕜 hpq) (kirchhoffOp_nonneg o hσ)
  exact existsUnique_effectiveOp_relaxed (isOrthogonalTriple_dipole 𝕜 hpq)
    (isSelfAdjoint_zBlockUpperLeft_of_nonneg _ hUL)
    (ker_zBlock11_le_ker_zBlock01_of_zBlockUpperLeft_nonneg _ hUL)

theorem isSelfAdjoint_dipoleEffectiveOp (hσ : 0 ≤ σ) (hpq : p ≠ q) :
    IsSelfAdjoint (dipoleEffectiveOp o σ hpq) := by
  rw [dipoleEffectiveOp_def]
  exact (relaxedEffectiveOp_nonneg_and_le_of_nonneg _ (kirchhoffOp_nonneg o hσ)).2.1

theorem dipoleEffectiveOp_nonneg (hσ : 0 ≤ σ) (hpq : p ≠ q) : 0 ≤ dipoleEffectiveOp o σ hpq := by
  rw [dipoleEffectiveOp_def]
  exact (relaxedEffectiveOp_nonneg_and_le_of_nonneg _ (kirchhoffOp_nonneg o hσ)).2.2.2.1

theorem dipoleEffectiveOp_le_zBlock00 (hσ : 0 ≤ σ) (hpq : p ≠ q) :
    dipoleEffectiveOp o σ hpq ≤ zBlock00 (isOrthogonalTriple_dipole 𝕜 hpq) (kirchhoffOp o σ) := by
  rw [dipoleEffectiveOp_def]
  exact (relaxedEffectiveOp_nonneg_and_le_of_nonneg _ (kirchhoffOp_nonneg o hσ)).2.2.2.2
end DipoleZProblemProps

/-! ### Section 4: Effective Operator Representation of Effective Conductivity -/
section MainRepresentationDefs
variable {α : Type u} {β : Type v} {𝕜 : Type*} [RCLike 𝕜] {G : Graph α β}
  [Fintype V(G)] [Fintype E(G)] (o : G.Orientation)
  (σ : EuclideanSpace 𝕜 E(G) →L[𝕜] EuclideanSpace 𝕜 E(G)) {p q : V(G)} (hpq : p ≠ q)

/-- Effective conductivity $\sigma_{\mathrm{eff}}(p, q) = \langle \delta_p, (K_\sigma)_* \delta_p
\rangle_{\mathcal{U}} \in \mathbb{K}$ of an electrical network with respect to $p \ne q$. -/
def netEffectiveConductivity : 𝕜 :=
  ⟪(⟨euclidDeltaVec 𝕜 p, euclidDeltaVec_mem_dipoleU p⟩ : ↥(dipoleU 𝕜 p)),
    dipoleEffectiveOp o σ hpq ⟨euclidDeltaVec 𝕜 p, euclidDeltaVec_mem_dipoleU p⟩⟫_𝕜

theorem netEffectiveConductivity_def : netEffectiveConductivity o σ hpq =
    ⟪(⟨euclidDeltaVec 𝕜 p, euclidDeltaVec_mem_dipoleU p⟩ : ↥(dipoleU 𝕜 p)),
      dipoleEffectiveOp o σ hpq ⟨euclidDeltaVec 𝕜 p, euclidDeltaVec_mem_dipoleU p⟩⟫_𝕜 := by
  rw [netEffectiveConductivity]

/-- Network effective resistance $r_{\mathrm{eff}}(p, q) = \sigma_{\mathrm{eff}}(p, q)^{-1} \in
\mathrm{WithTop}\; \mathbb{K}$ with $r_{\mathrm{eff}} = \top$ when $\sigma_{\mathrm{eff}} = 0$. -/
def netEffectiveResistance : WithTop 𝕜 :=
  netEffectiveResistanceFromCond (netEffectiveConductivity o σ hpq)

theorem netEffectiveResistance_def : netEffectiveResistance o σ hpq =
    netEffectiveResistanceFromCond (netEffectiveConductivity o σ hpq) := by
  rw [netEffectiveResistance]

omit [Fintype V(G)] [Fintype E(G)] in
private lemma subtype_dipoleU_eq_smul (w : ↥(dipoleU 𝕜 p)) :
    w = (w : EuclideanSpace 𝕜 V(G)) p • ⟨euclidDeltaVec 𝕜 p, euclidDeltaVec_mem_dipoleU p⟩ :=
  Subtype.ext (eq_apply_smul_euclidDeltaVec_of_mem_dipoleU w.2)

/-- Effective-operator representation $\sigma_{\mathrm{eff}} I_{\mathcal{U}} = (K_\sigma)_*$. -/
theorem smul_one_eq_dipoleEffectiveOp :
    netEffectiveConductivity o σ hpq • (1 : ↥(dipoleU 𝕜 p) →L[𝕜] ↥(dipoleU 𝕜 p)) =
      dipoleEffectiveOp o σ hpq := by
  ext v₀; set δp : ↥(dipoleU 𝕜 p) := ⟨euclidDeltaVec 𝕜 p, euclidDeltaVec_mem_dipoleU p⟩
  have hδ : dipoleEffectiveOp o σ hpq δp = netEffectiveConductivity o σ hpq • δp := by
    rw [netEffectiveConductivity_def, Submodule.coe_inner, inner_euclidDeltaVec_left]
    exact subtype_dipoleU_eq_smul (dipoleEffectiveOp o σ hpq δp)
  conv_rhs => rw [subtype_dipoleU_eq_smul v₀, map_smul, hδ, smul_comm]
  rw [smul_apply, one_apply_eq_self, ← subtype_dipoleU_eq_smul v₀]
end MainRepresentationDefs

section MainRepresentationTheorem
variable {α : Type u} {β : Type v} {𝕜 : Type*} [RCLike 𝕜] {G : Graph α β}
  [Fintype V(G)] [Fintype E(G)] (o : G.Orientation)
  {σ : EuclideanSpace 𝕜 E(G) →L[𝕜] EuclideanSpace 𝕜 E(G)} {p q : V(G)}

omit [Fintype E(G)] in
private lemma inner_euclidConstOne_euclidDeltaVec (r : V(G)) :
    ⟪euclidConstOne 𝕜 V(G), euclidDeltaVec 𝕜 r⟫_𝕜 = 1 := by
  rw [← inner_conj_symm, inner_euclidDeltaVec_left, euclidConstOne_apply, map_one]

private lemma exists_unitDipolePotential (hσ : 0 ≤ σ) (hpq : p ≠ q) :
    ∃ v : ↥(dipoleE 𝕜 p q),
      kirchhoffOp o σ (euclidDeltaVec 𝕜 p + (v : EuclideanSpace 𝕜 V(G))) =
        netEffectiveConductivity o σ hpq • (euclidDeltaVec 𝕜 p - euclidDeltaVec 𝕜 q) := by
  set δp : ↥(dipoleU 𝕜 p) := ⟨euclidDeltaVec 𝕜 p, euclidDeltaVec_mem_dipoleU p⟩
  obtain ⟨⟨ρ₀, v, ρ⟩, hsol⟩ := exists_dipoleZSolution o hσ hpq δp
  have hρ₀ : ρ₀ = netEffectiveConductivity o σ hpq • δp := by
    rw [isEffectiveOp_dipoleEffectiveOp o hσ hpq δp ρ₀ v ρ hsol,
      ← smul_one_eq_dipoleEffectiveOp o σ hpq, smul_apply, one_apply_eq_self]
  have hZ := (isZSolution_iff (isOrthogonalTriple_dipole 𝕜 hpq) (kirchhoffOp o σ) δp
    (ρ₀, v, ρ)).mp hsol
  have hJ : (ρ : EuclideanSpace 𝕜 V(G)) ∈ dipoleU 𝕜 q := by
    rw [dipoleU_eq_span_euclidDeltaVec, ← dipoleJ_eq_span_euclidDeltaVec]; exact ρ.2
  have hρ_eq := eq_apply_smul_euclidDeltaVec_of_mem_dipoleU hJ
  have horth : ⟪euclidConstOne 𝕜 V(G),
      kirchhoffOp o σ ((δp : EuclideanSpace 𝕜 V(G)) + (v : _))⟫_𝕜 = 0 := by
    rw [inner_kirchhoffOp_right, netGrad_euclidConstOne, inner_zero_left]
  rw [← hZ, hρ₀, Submodule.coe_smul, hρ_eq, inner_add_right, inner_smul_right, inner_smul_right,
    inner_euclidConstOne_euclidDeltaVec, inner_euclidConstOne_euclidDeltaVec, mul_one,
    mul_one] at horth
  exact ⟨v, by rw [← hZ, hρ₀, Submodule.coe_smul, hρ_eq, eq_neg_of_add_eq_zero_right horth,
    neg_smul, ← sub_eq_add_neg, ← smul_sub]⟩

/-- Under $0 \le \sigma$, `netEffectiveConductivity o σ hpq` satisfies `IsNetEffectiveConductivity`.
-/
theorem isNetEffectiveConductivity_netEffectiveConductivity (hσ : 0 ≤ σ) (hpq : p ≠ q) :
    IsNetEffectiveConductivity o σ p q (netEffectiveConductivity o σ hpq) := by
  rw [isNetEffectiveConductivity_iff]; intro j u hu
  set δp : ↥(dipoleU 𝕜 p) := ⟨euclidDeltaVec 𝕜 p, euclidDeltaVec_mem_dipoleU p⟩
  set v₀' : ↥(dipoleU 𝕜 p) := (u p - u q) • δp; set ρ₀' : ↥(dipoleU 𝕜 p) := j • δp
  set ρ' : ↥(dipoleJ 𝕜 q) := (-j) • ⟨euclidDeltaVec 𝕜 q, euclidDeltaVec_mem_dipoleJ q⟩
  have hv'_mem : u - u q • euclidConstOne 𝕜 V(G) - (u p - u q) • euclidDeltaVec 𝕜 p ∈
      dipoleE 𝕜 p q := mem_dipoleE_iff.mpr
    ⟨by simp only [WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_smul, Pi.smul_apply,
          euclidConstOne_apply, euclidDeltaVec_apply_self, smul_eq_mul, mul_one]; ring,
     by simp only [WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_smul, Pi.smul_apply,
          euclidConstOne_apply, euclidDeltaVec_apply_of_ne 𝕜 hpq.symm, smul_eq_mul, mul_one,
          mul_zero]; ring⟩
  let v' : ↥(dipoleE 𝕜 p q) := ⟨_, hv'_mem⟩
  have hsum_u : (v₀' : EuclideanSpace 𝕜 V(G)) + (v' : _) = u - u q • euclidConstOne 𝕜 V(G) := by
    change (u p - u q) • euclidDeltaVec 𝕜 p +
      (u - u q • euclidConstOne 𝕜 V(G) - (u p - u q) • euclidDeltaVec 𝕜 p) = _; abel
  have hsol : IsZSolution (isOrthogonalTriple_dipole 𝕜 hpq) (kirchhoffOp o σ) v₀'
      (ρ₀', v', ρ') := by
    rw [isZSolution_iff, hsum_u, map_sub, map_smul, kirchhoffOp_euclidConstOne, smul_zero,
      sub_zero, hu]
    change j • euclidDeltaVec 𝕜 p + (-j) • euclidDeltaVec 𝕜 q = _
    rw [neg_smul, ← sub_eq_add_neg, smul_sub]
  have hρ₀' : ρ₀' = netEffectiveConductivity o σ hpq • v₀' := by
    rw [isEffectiveOp_dipoleEffectiveOp o hσ hpq v₀' ρ₀' v' ρ' hsol,
      ← smul_one_eq_dipoleEffectiveOp o σ hpq, smul_apply, one_apply_eq_self]
  simpa only [ρ₀', v₀', δp, Submodule.coe_smul, WithLp.ofLp_smul, Pi.smul_apply,
    euclidDeltaVec_apply_self, smul_eq_mul, mul_one] using
    congr_fun (congrArg WithLp.ofLp (congrArg Subtype.val hρ₀')) p

/-- Existence and uniqueness of the effective conductivity $\sigma_{\mathrm{eff}}(p, q)$. -/
theorem existsUnique_netEffectiveConductivity (hσ : 0 ≤ σ) (hpq : p ≠ q) :
    ∃! σ_eff : 𝕜, IsNetEffectiveConductivity o σ p q σ_eff := by
  refine ⟨netEffectiveConductivity o σ hpq,
    isNetEffectiveConductivity_netEffectiveConductivity o hσ hpq, fun σ' hσ' ↦ ?_⟩
  obtain ⟨v, hv⟩ := exists_unitDipolePotential o hσ hpq; have hvpq := mem_dipoleE_iff.mp v.2
  have h1 := (isNetEffectiveConductivity_iff o σ p q σ').mp hσ'
    (netEffectiveConductivity o σ hpq) (euclidDeltaVec 𝕜 p + (v : _)) hv
  simp only [WithLp.ofLp_add, Pi.add_apply, euclidDeltaVec_apply_self,
    euclidDeltaVec_apply_of_ne 𝕜 hpq.symm, hvpq.1, hvpq.2, add_zero, sub_zero, mul_one] at h1
  exact h1.symm

theorem re_netEffectiveConductivity_nonneg (hσ : 0 ≤ σ) (hpq : p ≠ q) :
    0 ≤ RCLike.re (netEffectiveConductivity o σ hpq) := by
  rw [netEffectiveConductivity_def, inner_re_symm]
  exact (nonneg_iff_isPositive.mp (dipoleEffectiveOp_nonneg o hσ hpq)).re_inner_nonneg_left _

theorem coe_re_netEffectiveConductivity (hσ : 0 ≤ σ) (hpq : p ≠ q) :
    (RCLike.re (netEffectiveConductivity o σ hpq) : 𝕜) = netEffectiveConductivity o σ hpq := by
  have hsym := isSelfAdjoint_iff_isSymmetric.mp (isSelfAdjoint_dipoleEffectiveOp o hσ hpq)
  rw [netEffectiveConductivity_def, inner_re_symm]
  exact (hsym.coe_re_inner_apply_self _).trans (hsym _ _)

/-- Positivity $0 \le \sigma_{\mathrm{eff}}(p, q)$ in `ComplexOrder` under $0 \le \sigma$. -/
theorem netEffectiveConductivity_nonneg (hσ : 0 ≤ σ) (hpq : p ≠ q) :
    0 ≤ netEffectiveConductivity o σ hpq := by
  rw [← coe_re_netEffectiveConductivity o hσ hpq, RCLike.ofReal_nonneg]
  exact re_netEffectiveConductivity_nonneg o hσ hpq
end MainRepresentationTheorem

/-! ### Section 5: Connectedness and Kernel Characterizations -/
section ConnectednessCharacterizations
variable {α : Type u} {β : Type v} {𝕜 : Type*} [RCLike 𝕜] {G : Graph α β}
  [Fintype V(G)] [Fintype E(G)] (o : G.Orientation)
  {σ : EuclideanSpace 𝕜 E(G) →L[𝕜] EuclideanSpace 𝕜 E(G)} {p q : V(G)}

omit [Fintype V(G)] [Fintype E(G)] in
private lemma connectedComponentOf_eq_iff_reachable (r s : V(G)) :
    G.connectedComponentOf r.1 r.2 = G.connectedComponentOf s.1 s.2 ↔ G.Reachable r.1 s.1 :=
  ⟨fun h ↦ (G.mem_vertexSet_connectedComponentOf_iff r.2).mp
    (h ▸ G.mem_vertexSet_connectedComponentOf_self s.2),
   fun hr ↦ ConnectedComponent.eq_of_mem_of_mem
    ((G.mem_vertexSet_connectedComponentOf_iff r.2).mpr hr)
    (G.mem_vertexSet_connectedComponentOf_self s.2)⟩

/-- Corollary `\label{cor:EffConductivityAndConnectedness}`(a): if $p$ and $q$ lie in distinct
connected components of $G$, then $\sigma_{\mathrm{eff}}(p, q) = 0$. -/
theorem netEffectiveConductivity_eq_zero_of_connectedComponentOf_ne (hσ : 0 ≤ σ) (hpq : p ≠ q)
    (hcomp : G.connectedComponentOf p.1 p.2 ≠ G.connectedComponentOf q.1 q.2) :
    netEffectiveConductivity o σ hpq = 0 := by
  let C := G.connectedComponentOf p.1 p.2
  have hpC : (p : α) ∈ V(C.1) := G.mem_vertexSet_connectedComponentOf_self p.2
  have hqC : (q : α) ∉ V(C.1) := fun hq ↦
    hcomp (ConnectedComponent.eq_of_mem_of_mem hq (G.mem_vertexSet_connectedComponentOf_self q.2))
  have h0 := isNetEffectiveConductivity_netEffectiveConductivity o hσ hpq 0 (compIndicator 𝕜 C)
    (by rw [kirchhoffOp_compIndicator, zero_smul])
  rw [compIndicator_apply_of_mem hpC, compIndicator_apply_of_notMem hqC, sub_zero, mul_one] at h0
  exact h0.symm

/-- Reachability phrasing of Corollary `\label{cor:EffConductivityAndConnectedness}`(a). -/
theorem netEffectiveConductivity_eq_zero_of_not_reachable (hσ : 0 ≤ σ) (hpq : p ≠ q)
    (hnr : ¬ G.Reachable p.1 q.1) : netEffectiveConductivity o σ hpq = 0 :=
  netEffectiveConductivity_eq_zero_of_connectedComponentOf_ne o hσ hpq
    (mt (connectedComponentOf_eq_iff_reachable p q).mp hnr)

/-- Corollary `\label{cor:EffConductivityAndConnectedness}`(b): $\sigma_{\mathrm{eff}}(p, q) = 0$
iff there exists $V \in \mathrm{ran}\, D \cap \ker \sigma$ with $V = Du$ and $u(p) \ne u(q)$. -/
theorem netEffectiveConductivity_eq_zero_iff (hσ : 0 ≤ σ) (hpq : p ≠ q) :
    netEffectiveConductivity o σ hpq = 0 ↔
      ∃ V ∈ LinearMap.range (netGrad o 𝕜).toLinearMap ⊓ LinearMap.ker σ.toLinearMap,
        ∃ u : EuclideanSpace 𝕜 V(G), netGrad o 𝕜 u = V ∧ u p ≠ u q := by
  refine ⟨fun h0 ↦ ?_, fun ⟨V, ⟨_, hVker⟩, u, hDu, hupq⟩ ↦ ?_⟩
  · obtain ⟨v, hv⟩ := exists_unitDipolePotential o hσ hpq; rw [h0, zero_smul] at hv
    have hσDu := (kirchhoffOp_eq_zero_iff_apply_netGrad_eq_zero o hσ _).mp hv
    have hvpq := mem_dipoleE_iff.mp v.2
    exact ⟨netGrad o 𝕜 (euclidDeltaVec 𝕜 p + (v : _)), ⟨⟨_, rfl⟩, hσDu⟩,
      euclidDeltaVec 𝕜 p + (v : _), rfl,
      by simp [euclidDeltaVec_apply_of_ne 𝕜 hpq.symm, hvpq.1, hvpq.2]⟩
  · subst hDu
    have hKu : kirchhoffOp o σ u = (0 : 𝕜) • (euclidDeltaVec 𝕜 p - euclidDeltaVec 𝕜 q) := by
      rw [kirchhoffOp_apply, show σ (netGrad o 𝕜 u) = 0 from hVker, map_zero, neg_zero, zero_smul]
    exact (mul_eq_zero.mp (isNetEffectiveConductivity_netEffectiveConductivity o hσ hpq 0 u
      hKu).symm).resolve_right (sub_ne_zero.mpr hupq)

/-- Corollary `\label{cor:EffConductivityAndConnectedness}`(c): when $\sigma$ is invertible and
$0 \le \sigma$, $\sigma_{\mathrm{eff}}(p, q) \ne 0$ iff $p$ and $q$ lie in the same component. -/
theorem netEffectiveConductivity_ne_zero_iff_connectedComponentOf_eq (hσ : 0 ≤ σ) (hunit : IsUnit σ)
    (hpq : p ≠ q) : netEffectiveConductivity o σ hpq ≠ 0 ↔
      G.connectedComponentOf p.1 p.2 = G.connectedComponentOf q.1 q.2 := by
  refine ⟨fun hne ↦ by_contra fun hcomp ↦
    hne (netEffectiveConductivity_eq_zero_of_connectedComponentOf_ne o hσ hpq hcomp),
    fun hcomp h0 ↦ ?_⟩
  obtain ⟨V, ⟨_, hVker⟩, u, hDu, hupq⟩ := (netEffectiveConductivity_eq_zero_iff o hσ hpq).mp h0
  have hV0 : V = 0 := (isUnit_iff_bijective.mp hunit).1 (by simpa using hVker)
  have hu_ker : u ∈ Submodule.span 𝕜 (Set.range (compIndicator 𝕜 (G := G))) := by
    rw [← ker_netGrad_eq_span_compIndicator o, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
      hDu, hV0]
  refine hupq (Submodule.span_induction ?_ (by simp)
    (fun x y _ _ hx hy ↦ by simp [hx, hy]) (fun c x _ hx ↦ by simp [hx]) hu_ker)
  rintro _ ⟨C, rfl⟩; by_cases hpC : (p : α) ∈ V(C.1)
  · have hqC : (q : α) ∈ V(C.1) := by
      rw [ConnectedComponent.eq_of_mem_of_mem hpC (G.mem_vertexSet_connectedComponentOf_self p.2),
        hcomp]; exact G.mem_vertexSet_connectedComponentOf_self q.2
    rw [compIndicator_apply_of_mem hpC, compIndicator_apply_of_mem hqC]
  · have hqC : (q : α) ∉ V(C.1) := fun hq ↦ hpC <| by
      rw [ConnectedComponent.eq_of_mem_of_mem hq (G.mem_vertexSet_connectedComponentOf_self q.2),
        ← hcomp]; exact G.mem_vertexSet_connectedComponentOf_self p.2
    rw [compIndicator_apply_of_notMem hpC, compIndicator_apply_of_notMem hqC]

/-- Reachability phrasing of Corollary `\label{cor:EffConductivityAndConnectedness}`(c). -/
theorem netEffectiveConductivity_ne_zero_iff_reachable (hσ : 0 ≤ σ) (hunit : IsUnit σ)
    (hpq : p ≠ q) : netEffectiveConductivity o σ hpq ≠ 0 ↔ G.Reachable p.1 q.1 := by
  rw [netEffectiveConductivity_ne_zero_iff_connectedComponentOf_eq o hσ hunit hpq,
    connectedComponentOf_eq_iff_reachable]
end ConnectednessCharacterizations

/-! ### Section 6: Two-Edge Example — Printed-Endpoint Disproof and Sharp Loopless Path Repair -/
section TwoEdgeExample

/-- Concrete three-node, two-edge multigraph realizing the printed endpoints
$(e_1)_- = 0, (e_1)_+ = 1, (e_2)_- = 1, (e_2)_+ = 1$ in `aipsamp.tex:2341`. -/
def printedExampleGraph : Graph (Fin 3) (Fin 2) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e x y := if e = 0 then (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) else x = 1 ∧ y = 1
  isLink_symm e _ := ⟨fun x y h ↦ by fin_cases e <;> simp_all only [or_comm, and_comm]⟩
  eq_or_eq_of_isLink_of_isLink e x y z w h1 h2 := by
    fin_cases e
    · simp only at h1 h2
      rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    · simp only at h1 h2; simp [h1.1, h2.1, h2.2]
  edge_mem_iff_exists_isLink e :=
    ⟨fun _ ↦ by fin_cases e; exacts [⟨0, 1, Or.inl ⟨rfl, rfl⟩⟩, ⟨1, 1, ⟨rfl, rfl⟩⟩],
      fun _ ↦ trivial⟩
  left_mem_of_isLink _ _ _ _ := trivial

@[simp] private lemma vertexSet_printedExampleGraph : V(printedExampleGraph) = Set.univ := by
  rw [printedExampleGraph]
@[simp] private lemma edgeSet_printedExampleGraph : E(printedExampleGraph) = Set.univ := by
  rw [printedExampleGraph]
private lemma isLink_printedExampleGraph (e : Fin 2) (x y : Fin 3) :
    printedExampleGraph.IsLink e x y ↔
      if e = 0 then (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) else x = 1 ∧ y = 1 := by
  conv_lhs => rw [printedExampleGraph]
instance instFintypeVertexPrintedExampleGraph : Fintype V(printedExampleGraph) :=
  Fintype.ofFinite V(printedExampleGraph)
instance instFintypeEdgePrintedExampleGraph : Fintype E(printedExampleGraph) :=
  Fintype.ofFinite E(printedExampleGraph)
instance instNonemptyVertexPrintedExampleGraph : Nonempty V(printedExampleGraph) := ⟨⟨0, by simp⟩⟩

/-- Orientation of `printedExampleGraph` with printed endpoints $(0, 1)$ and $(1, 1)$. -/
def printedExampleOrientation : printedExampleGraph.Orientation where
  tail e := if e.1 = 0 then ⟨0, by simp⟩ else ⟨1, by simp⟩
  head _ := ⟨1, by simp⟩
  isLink := fun ⟨e, _⟩ ↦ by rw [isLink_printedExampleGraph]; fin_cases e <;> simp

/-- Disproof of looplessness for `printedExampleGraph`: edge `1` is a self-loop at vertex `1`. -/
theorem not_loopless_printedExampleGraph : ¬ printedExampleGraph.Loopless := fun h ↦
  h.not_isLoopAt 1 1 (by rw [IsLoopAt, isLink_printedExampleGraph]; decide)

/-- Disproof of connectedness for `printedExampleGraph`: vertex `2` is isolated. -/
theorem not_connected_printedExampleGraph : ¬ printedExampleGraph.Connected := by
  rw [connected_iff_ker_netGrad_eq_span_euclidConstOne (𝕜 := ℝ) printedExampleOrientation]
  intro hker
  let p₂ : V(printedExampleGraph) := ⟨2, by simp⟩; let p₀ : V(printedExampleGraph) := ⟨0, by simp⟩
  have hmem : euclidDeltaVec ℝ p₂ ∈
      LinearMap.ker (netGrad printedExampleOrientation ℝ).toLinearMap := by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]; ext ⟨e, he⟩
    rw [netGrad_apply, WithLp.ofLp_zero, Pi.zero_apply]
    have hhead : printedExampleOrientation.head ⟨e, he⟩ = ⟨1, by simp⟩ := by
      rw [printedExampleOrientation]
    have htail : printedExampleOrientation.tail ⟨e, he⟩ =
        if e = 0 then ⟨0, by simp⟩ else ⟨1, by simp⟩ := by rw [printedExampleOrientation]
    rw [hhead, htail]; fin_cases e <;> simp [p₂, euclidDeltaVec_apply_of_ne]
  rw [hker, Submodule.mem_span_singleton] at hmem; obtain ⟨c, hc⟩ := hmem
  have h2 := congr_fun (congrArg WithLp.ofLp hc) p₂
  have h0 := congr_fun (congrArg WithLp.ofLp hc) p₀
  simp only [WithLp.ofLp_smul, Pi.smul_apply, euclidConstOne_apply, smul_eq_mul, mul_one,
    euclidDeltaVec_apply_self, euclidDeltaVec_apply_of_ne ℝ (show p₀ ≠ p₂ by decide)] at h2 h0
  exact one_ne_zero (h2.symm.trans h0)

/-- `printedExampleGraph` does not have a single connected component ($k \ne 1$). -/
theorem componentCount_printedExampleGraph_ne_one : printedExampleGraph.componentCount ≠ 1 :=
  mt printedExampleGraph.componentCount_eq_one_iff.mp not_connected_printedExampleGraph

/-- Repaired three-node, two-edge loopless path graph $0 - 1 - 2$ with
$(e_1)_- = 0, (e_1)_+ = 1, (e_2)_- = 1, (e_2)_+ = 2$. -/
def repairedExampleGraph : Graph (Fin 3) (Fin 2) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e x y :=
    if e = 0 then (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) else (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1)
  isLink_symm e _ := ⟨fun x y h ↦ by fin_cases e <;> simp_all only [or_comm, and_comm]⟩
  eq_or_eq_of_isLink_of_isLink e x y z w h1 h2 := by
    fin_cases e <;> rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  edge_mem_iff_exists_isLink e :=
    ⟨fun _ ↦ by fin_cases e; exacts [⟨0, 1, Or.inl ⟨rfl, rfl⟩⟩, ⟨1, 2, Or.inl ⟨rfl, rfl⟩⟩],
      fun _ ↦ trivial⟩
  left_mem_of_isLink _ _ _ _ := trivial

@[simp] private lemma vertexSet_repairedExampleGraph : V(repairedExampleGraph) = Set.univ := by
  rw [repairedExampleGraph]
@[simp] private lemma edgeSet_repairedExampleGraph : E(repairedExampleGraph) = Set.univ := by
  rw [repairedExampleGraph]
private lemma isLink_repairedExampleGraph (e : Fin 2) (x y : Fin 3) :
    repairedExampleGraph.IsLink e x y ↔
      if e = 0 then (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) else (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1) := by
  conv_lhs => rw [repairedExampleGraph]
instance instFintypeVertexRepairedExampleGraph : Fintype V(repairedExampleGraph) :=
  Fintype.ofFinite V(repairedExampleGraph)
instance instFintypeEdgeRepairedExampleGraph : Fintype E(repairedExampleGraph) :=
  Fintype.ofFinite E(repairedExampleGraph)
instance instNonemptyVertexRepairedExampleGraph : Nonempty V(repairedExampleGraph) :=
  ⟨⟨0, by simp⟩⟩
instance instLooplessRepairedExampleGraph : repairedExampleGraph.Loopless where
  not_isLoopAt e x := by
    rw [IsLoopAt, isLink_repairedExampleGraph]; fin_cases e <;> fin_cases x <;> decide

/-- Orientation $0 \to 1 \to 2$ of `repairedExampleGraph`. -/
def repairedExampleOrientation : repairedExampleGraph.Orientation where
  tail e := if e.1 = 0 then ⟨0, by simp⟩ else ⟨1, by simp⟩
  head e := if e.1 = 0 then ⟨1, by simp⟩ else ⟨2, by simp⟩
  isLink := fun ⟨e, _⟩ ↦ by
    rw [isLink_repairedExampleGraph]; fin_cases e <;> exact Or.inl ⟨rfl, rfl⟩

@[simp] private lemma repairedExampleOrientation_tail (e : E(repairedExampleGraph)) :
    repairedExampleOrientation.tail e =
      if e.1 = 0 then ⟨0, by simp⟩ else ⟨1, by simp⟩ := by rw [repairedExampleOrientation]
@[simp] private lemma repairedExampleOrientation_head (e : E(repairedExampleGraph)) :
    repairedExampleOrientation.head e =
      if e.1 = 0 then ⟨1, by simp⟩ else ⟨2, by simp⟩ := by rw [repairedExampleOrientation]

theorem connected_repairedExampleGraph : repairedExampleGraph.Connected := by
  rw [connected_iff_ker_netGrad_eq_span_euclidConstOne (𝕜 := ℝ) repairedExampleOrientation]
  refine le_antisymm ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
    (euclidConstOne_mem_ker_netGrad repairedExampleOrientation)))
  intro f hf; rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hf
  have he0 := congr_fun (congrArg WithLp.ofLp hf) ⟨0, by simp⟩
  have he1 := congr_fun (congrArg WithLp.ofLp hf) ⟨1, by simp⟩
  simp only [netGrad_apply, repairedExampleOrientation_head, repairedExampleOrientation_tail,
    ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, WithLp.ofLp_zero, Pi.zero_apply,
    sub_eq_zero] at he0 he1
  refine Submodule.mem_span_singleton.mpr ⟨f ⟨0, by simp⟩, ?_⟩
  ext ⟨p, _⟩; rw [WithLp.ofLp_smul, Pi.smul_apply, euclidConstOne_apply, smul_eq_mul, mul_one]
  fin_cases p
  · rfl
  · exact he0.symm
  · exact he0.symm.trans he1.symm

/-- Repaired counterexample to the converse of `\label{cor:EffConductivityAndConnectedness}`(a):
`repairedExampleGraph` is loopless and connected ($k = 1$), $p = 0$ and $q = 1$ share a component,
$\sigma = \chi_{e_2} I \ge 0$, yet $\sigma_{\mathrm{eff}}(p, q) = 0$. -/
theorem repairedExample_effectiveConductivity_eq_zero (𝕜 : Type*) [RCLike 𝕜] :
    let p : V(repairedExampleGraph) := ⟨0, by simp⟩
    let q : V(repairedExampleGraph) := ⟨1, by simp⟩
    let e₂ : E(repairedExampleGraph) := ⟨1, by simp⟩
    let σ := euclidMulDiag (euclidDeltaVec 𝕜 e₂)
    ∃ hpq : p ≠ q, repairedExampleGraph.Loopless ∧ repairedExampleGraph.Connected ∧
      repairedExampleGraph.connectedComponentOf p.1 p.2 =
        repairedExampleGraph.connectedComponentOf q.1 q.2 ∧ 0 ≤ σ ∧
      netGrad repairedExampleOrientation 𝕜 (euclidDeltaVec 𝕜 p) ∈
        LinearMap.range (netGrad repairedExampleOrientation 𝕜).toLinearMap ⊓
          LinearMap.ker σ.toLinearMap ∧
      netEffectiveConductivity repairedExampleOrientation σ hpq = 0 := by
  dsimp only
  let p : V(repairedExampleGraph) := ⟨0, by simp⟩; let q : V(repairedExampleGraph) := ⟨1, by simp⟩
  let e₂ : E(repairedExampleGraph) := ⟨1, by simp⟩; let σ := euclidMulDiag (euclidDeltaVec 𝕜 e₂)
  have hpq : p ≠ q := by decide
  have hconn := connected_repairedExampleGraph
  have hcomp := (connectedComponentOf_eq_iff_reachable p q).mpr (hconn.reachable p.2 q.2)
  have hσ : 0 ≤ σ := by
    let w : E(repairedExampleGraph) → ℝ := fun e ↦ if e = e₂ then 1 else 0
    have hw : euclidDeltaVec 𝕜 e₂ = WithLp.toLp 2 fun e ↦ (w e : 𝕜) := by
      ext e; by_cases he : e = e₂ <;> simp [w, he]
    rw [show σ = euclidMulDiag (fun e ↦ (w e : 𝕜)) by dsimp only [σ]; rw [hw]]
    exact euclidMulDiag_nonneg fun e ↦ by dsimp only [w]; split_ifs <;> norm_num
  have hker : σ (netGrad repairedExampleOrientation 𝕜 (euclidDeltaVec 𝕜 p)) = 0 := by
    ext ⟨e, _⟩; rw [euclidMulDiag_apply, netGrad_apply, WithLp.ofLp_zero, Pi.zero_apply]
    fin_cases e <;> simp [p, e₂, Subtype.ext_iff, euclidDeltaVec_apply_of_ne]
  have hmem : netGrad repairedExampleOrientation 𝕜 (euclidDeltaVec 𝕜 p) ∈
      LinearMap.range (netGrad repairedExampleOrientation 𝕜).toLinearMap ⊓
        LinearMap.ker σ.toLinearMap := ⟨⟨_, rfl⟩, hker⟩
  exact ⟨hpq, inferInstance, hconn, hcomp, hσ, hmem,
    (netEffectiveConductivity_eq_zero_iff repairedExampleOrientation hσ hpq).mpr
      ⟨_, hmem, euclidDeltaVec 𝕜 p, rfl, by simp [euclidDeltaVec_apply_of_ne 𝕜 hpq.symm]⟩⟩
end TwoEdgeExample

/-! ### Section 7: Relationship to the Dirichlet-to-Neumann Map and Series Witness -/
section RelationshipToDtNMap
variable {α : Type u} {β : Type v} {𝕜 : Type*} [RCLike 𝕜] {G : Graph α β}
  [Fintype V(G)] [Fintype E(G)]

/-- Rank-one representation of `dtnMap` when $P_{\partial G} = \{p, q\}$ and $P_{G^\circ} \ne
\emptyset$: $\Lambda_\sigma(f) = \sigma_{\mathrm{eff}} \langle (\delta_p - \delta_q)|_B, f \rangle
(\delta_p - \delta_q)|_B$. -/
theorem dtnMap_apply_of_coe_eq_pair (o : G.Orientation)
    {σ : EuclideanSpace 𝕜 E(G) →L[𝕜] EuclideanSpace 𝕜 E(G)} (hσ : 0 ≤ σ)
    {p q : V(G)} (hpq : p ≠ q) {B I : Finset V(G)} (hBI : IsNodePartition B I)
    (hB : (B : Set V(G)) = {p, q}) (f : EuclideanSpace 𝕜 ↥B) :
    dtnMap o σ B I f =
      (netEffectiveConductivity o σ hpq *
        ⟪nodeRestrict B (euclidDeltaVec 𝕜 p - euclidDeltaVec 𝕜 q), f⟫_𝕜) •
        nodeRestrict B (euclidDeltaVec 𝕜 p - euclidDeltaVec 𝕜 q) := by
  classical
  have hpB : p ∈ B := by rw [← Finset.mem_coe, hB]; simp
  have hqB : q ∈ B := by rw [← Finset.mem_coe, hB]; simp
  let pB : ↥B := ⟨p, hpB⟩; let qB : ↥B := ⟨q, hqB⟩
  have hpqB : pB ≠ qB := fun h ↦ hpq (congrArg Subtype.val h)
  have hB_cases : ∀ x : ↥B, x = pB ∨ x = qB := fun ⟨x, hx⟩ ↦ by
    rcases (hB ▸ hx : x ∈ ({p, q} : Set V(G))) with rfl | rfl <;> simp [pB, qB]
  obtain ⟨u, hu⟩ := exists_discreteDirichletSol o hBI hσ f
  obtain ⟨huI, huB⟩ := (isDiscreteDirichletSol_iff o σ B I f u).mp hu
  have hΛu : dtnMap o σ B I f = nodeRestrict B (kirchhoffOp o σ u) := by
    rw [← huB, (isDtNMap_iff o σ B I _).mp (isDtNMap_dtnMap o hBI hσ) u huI, boundaryCurrent_def]
  set g := dtnMap o σ B I f
  have hsum_zero : g pB + g qB = 0 := by
    have huniv : (Finset.univ : Finset ↥B) = {pB, qB} := by ext x; simp [hB_cases x]
    have hadj := adjoint_inner_left (dtnMap o σ B I) f (euclidConstOne 𝕜 ↥B)
    rw [(isSelfAdjoint_dtnMap o hBI hσ).adjoint_eq, dtnMap_euclidConstOne o hBI hσ,
      inner_zero_left] at hadj
    have hin : ⟪euclidConstOne 𝕜 ↥B, g⟫_𝕜 = 0 := hadj.symm
    rwa [inner_euclidConstOne_left, huniv, Finset.sum_pair hpqB] at hin
  have hgq : g qB = -g pB := eq_neg_of_add_eq_zero_right hsum_zero; set j : 𝕜 := g pB
  have hg_eq : g = j • nodeRestrict B (euclidDeltaVec 𝕜 p - euclidDeltaVec 𝕜 q) := by
    ext x; rw [WithLp.ofLp_smul, Pi.smul_apply, nodeRestrict_apply, WithLp.ofLp_sub, Pi.sub_apply,
      smul_eq_mul]
    rcases hB_cases x with rfl | rfl
    · simp [pB, j, euclidDeltaVec_apply_of_ne 𝕜 hpq]
    · simp [qB, hgq, j, euclidDeltaVec_apply_of_ne 𝕜 hpq.symm]
  have hzeroExt_dipole :
      nodeZeroExt B (nodeRestrict B (euclidDeltaVec 𝕜 p - euclidDeltaVec 𝕜 q)) =
        euclidDeltaVec 𝕜 p - euclidDeltaVec 𝕜 q := by
    ext y; by_cases hy : y ∈ B
    · simp [hy]
    · have hyn : y ∉ ({p, q} : Set V(G)) := fun hm ↦ hy (by rwa [← Finset.mem_coe, hB])
      rw [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hyn
      rw [nodeZeroExt_apply_of_notMem _ hy, WithLp.ofLp_sub, Pi.sub_apply,
        euclidDeltaVec_apply_of_ne 𝕜 hyn.1, euclidDeltaVec_apply_of_ne 𝕜 hyn.2, sub_self]
  have hKu : kirchhoffOp o σ u = j • (euclidDeltaVec 𝕜 p - euclidDeltaVec 𝕜 q) := by
    rw [← add_nodeZeroExt_nodeRestrict hBI (kirchhoffOp o σ u), ← hΛu, huI, map_zero, add_zero,
      hg_eq, map_smul, hzeroExt_dipole]
  have hj_eq := isNetEffectiveConductivity_netEffectiveConductivity o hσ hpq j u hKu
  have hinner : ⟪nodeRestrict B (euclidDeltaVec 𝕜 p - euclidDeltaVec 𝕜 q), f⟫_𝕜 = u p - u q := by
    rw [inner_nodeRestrict_left, inner_sub_left, inner_euclidDeltaVec_left,
      inner_euclidDeltaVec_left, nodeZeroExt_apply_of_mem f hpB, nodeZeroExt_apply_of_mem f hqB,
      ← huB, nodeRestrict_apply, nodeRestrict_apply]
  rw [hg_eq, hj_eq, hinner]

/-- Bundled `InnerProductSpace.rankOne` operator identity for `dtnMap` on $B = \{p, q\}$. -/
theorem dtnMap_eq_smul_rankOne_of_coe_eq_pair (o : G.Orientation)
    {σ : EuclideanSpace 𝕜 E(G) →L[𝕜] EuclideanSpace 𝕜 E(G)} (hσ : 0 ≤ σ)
    {p q : V(G)} (hpq : p ≠ q) {B I : Finset V(G)} (hBI : IsNodePartition B I)
    (hB : (B : Set V(G)) = {p, q}) :
    dtnMap o σ B I = netEffectiveConductivity o σ hpq • InnerProductSpace.rankOne 𝕜
      (nodeRestrict B (euclidDeltaVec 𝕜 p - euclidDeltaVec 𝕜 q))
      (nodeRestrict B (euclidDeltaVec 𝕜 p - euclidDeltaVec 𝕜 q)) := by
  ext f x; rw [dtnMap_apply_of_coe_eq_pair o hσ hpq hBI hB f, smul_apply,
    InnerProductSpace.rankOne_apply, smul_smul]

omit [Fintype V(G)] [Fintype E(G)] in
/-- Two-node boundary `Finset` $P_{\partial G} = \{p, q\}$ defined without `DecidableEq`. -/
def dipoleBoundary (p q : V(G)) : Finset V(G) := by classical exact {p, q}

omit [Fintype E(G)] in
/-- Complementary interior `Finset` $P_{G^\circ} = P_G \setminus \{p, q\}$. -/
def dipoleInterior (p q : V(G)) : Finset V(G) := by classical exact Finset.univ \ {p, q}

omit [Fintype V(G)] [Fintype E(G)] in
@[simp] theorem coe_dipoleBoundary (p q : V(G)) :
    (dipoleBoundary p q : Set V(G)) = {p, q} := by classical ext x; simp [dipoleBoundary]

omit [Fintype E(G)] in
@[simp] theorem coe_dipoleInterior (p q : V(G)) :
    (dipoleInterior p q : Set V(G)) = Set.univ \ {p, q} := by classical ext x; simp [dipoleInterior]

omit [Fintype E(G)] in
/-- When $p \ne q$ and $\{p, q\} \subsetneq P_G$, `(dipoleBoundary p q, dipoleInterior p q)` is a
valid boundary/interior node partition. -/
theorem isNodePartition_dipoleBoundary {p q : V(G)} (_hpq : p ≠ q)
    (hsub : ({p, q} : Set V(G)) ⊂ Set.univ) :
    IsNodePartition (dipoleBoundary p q) (dipoleInterior p q) := by
  rw [isNodePartition_iff, coe_dipoleBoundary, coe_dipoleInterior, Set.union_sdiff_self,
    Set.union_univ]
  have hex : ∃ r : V(G), r ∉ ({p, q} : Set V(G)) := by
    by_contra! hall; exact hsub.ne (Set.eq_univ_of_forall hall)
  obtain ⟨r, hr⟩ := hex
  refine ⟨rfl, ?_, ⟨p, by rw [← Finset.mem_coe, coe_dipoleBoundary]; simp⟩,
    ⟨r, by rw [← Finset.mem_coe, coe_dipoleInterior]; exact ⟨trivial, hr⟩⟩⟩
  rw [← Finset.disjoint_coe, coe_dipoleBoundary, coe_dipoleInterior]
  exact disjoint_sdiff_self_right

/-- Direct two-node DtN representation for `(dipoleBoundary p q, dipoleInterior p q)`. -/
theorem dtnMap_dipoleBoundary_apply (o : G.Orientation)
    {σ : EuclideanSpace 𝕜 E(G) →L[𝕜] EuclideanSpace 𝕜 E(G)} (hσ : 0 ≤ σ)
    {p q : V(G)} (hpq : p ≠ q) (hsub : ({p, q} : Set V(G)) ⊂ Set.univ)
    (f : EuclideanSpace 𝕜 ↥(dipoleBoundary p q)) :
    dtnMap o σ (dipoleBoundary p q) (dipoleInterior p q) f =
      (netEffectiveConductivity o σ hpq *
        ⟪nodeRestrict (dipoleBoundary p q) (euclidDeltaVec 𝕜 p - euclidDeltaVec 𝕜 q), f⟫_𝕜) •
        nodeRestrict (dipoleBoundary p q) (euclidDeltaVec 𝕜 p - euclidDeltaVec 𝕜 q) :=
  dtnMap_apply_of_coe_eq_pair o hσ hpq (isNodePartition_dipoleBoundary hpq hsub)
    (coe_dipoleBoundary p q) f
end RelationshipToDtNMap

section SeriesNonVacuityWitness
/-- Joint non-vacuity witness on `repairedExampleGraph` ($0 \to 1 \to 2$) with $\sigma = 1$
between $p = 0$ and $q = 2$: $\sigma_{\mathrm{eff}}(0, 2) = 1/2$, $r_{\mathrm{eff}}(0, 2) = 2$,
and `dtnMap` on `dipoleBoundary p q` is nonzero. -/
theorem repairedExample_dtnMap_series_nonvacuous (𝕜 : Type*) [RCLike 𝕜] :
    let p : V(repairedExampleGraph) := ⟨0, by simp⟩
    let q : V(repairedExampleGraph) := ⟨2, by simp⟩
    let oneOp : EuclideanSpace 𝕜 E(repairedExampleGraph) →L[𝕜]
      EuclideanSpace 𝕜 E(repairedExampleGraph) := 1
    ∃ hpq : p ≠ q, ({p, q} : Set V(repairedExampleGraph)) ⊂ Set.univ ∧
      repairedExampleGraph.Loopless ∧ repairedExampleGraph.Connected ∧ IsUnit oneOp ∧ 0 ≤ oneOp ∧
      netEffectiveConductivity repairedExampleOrientation oneOp hpq = (2 : 𝕜)⁻¹ ∧
      netEffectiveResistance repairedExampleOrientation oneOp hpq = ↑(2 : 𝕜) ∧
      dtnMap repairedExampleOrientation oneOp (dipoleBoundary p q) (dipoleInterior p q) ≠ 0 := by
  dsimp only
  let p : V(repairedExampleGraph) := ⟨0, by simp⟩; let q : V(repairedExampleGraph) := ⟨2, by simp⟩
  let oneOp : EuclideanSpace 𝕜 E(repairedExampleGraph) →L[𝕜]
    EuclideanSpace 𝕜 E(repairedExampleGraph) := 1
  have hpq : p ≠ q := by decide
  have hsub : ({p, q} : Set V(repairedExampleGraph)) ⊂ Set.univ :=
    Set.ssubset_iff_subset_ne.mpr ⟨Set.subset_univ _, fun h ↦ by
      have h1 : (⟨1, by simp⟩ : V(repairedExampleGraph)) ∈ ({p, q} : Set _) := h.symm ▸ trivial
      simp [p, q, Subtype.ext_iff] at h1⟩
  have hpos : 0 ≤ oneOp := nonneg_iff_isPositive.mpr ContinuousLinearMap.isPositive_one
  let u : EuclideanSpace 𝕜 V(repairedExampleGraph) :=
    WithLp.toLp 2 fun x ↦ ((2 - x.1.val : ℕ) : 𝕜)
  have hDu : ∀ e : E(repairedExampleGraph),
      netGrad repairedExampleOrientation 𝕜 u e = -1 := by
    rintro ⟨e, _⟩; fin_cases e <;> simp [netGrad_apply, u]; norm_num
  have hsum_edge (g : E(repairedExampleGraph) → 𝕜) :
      (∑ e : E(repairedExampleGraph), g e) = g ⟨0, by simp⟩ + g ⟨1, by simp⟩ := by
    rw [show (Finset.univ : Finset E(repairedExampleGraph)) = {⟨0, by simp⟩, ⟨1, by simp⟩} by
      ext ⟨e, _⟩; fin_cases e <;> simp, Finset.sum_pair (by decide)]
  have hKu : kirchhoffOp repairedExampleOrientation oneOp u =
      (1 : 𝕜) • (euclidDeltaVec 𝕜 p - euclidDeltaVec 𝕜 q) := by
    ext ⟨x, _⟩
    rw [kirchhoffOp_one, comp_apply, neg_apply, WithLp.ofLp_neg, Pi.neg_apply, netDiv_apply,
      Finset.sum_filter, Finset.sum_filter, hsum_edge, hsum_edge, one_smul, WithLp.ofLp_sub,
      Pi.sub_apply]
    fin_cases x <;> simp [hDu, p, q, Subtype.ext_iff, euclidDeltaVec_apply_self,
      euclidDeltaVec_apply_of_ne]
  have h1 := isNetEffectiveConductivity_netEffectiveConductivity repairedExampleOrientation hpos
    hpq 1 u hKu
  rw [show u p - u q = 2 by simp [u, p, q]] at h1
  have htwo : (2 : 𝕜) ≠ 0 := two_ne_zero
  have hσ_eff : netEffectiveConductivity repairedExampleOrientation oneOp hpq = (2 : 𝕜)⁻¹ :=
    eq_inv_of_mul_eq_one_left h1.symm
  have hr_eff : netEffectiveResistance repairedExampleOrientation oneOp hpq = ↑(2 : 𝕜) := by
    rw [netEffectiveResistance_def, hσ_eff,
      netEffectiveResistanceFromCond_of_ne_zero (inv_ne_zero htwo), inv_inv]
  have hΛ_ne : dtnMap repairedExampleOrientation oneOp
      (dipoleBoundary p q) (dipoleInterior p q) ≠ 0 := fun h0 ↦ inv_ne_zero htwo <| by
    let w := nodeRestrict (dipoleBoundary p q) (euclidDeltaVec 𝕜 p - euclidDeltaVec 𝕜 q)
    have hpB : p ∈ dipoleBoundary p q := by rw [← Finset.mem_coe, coe_dipoleBoundary]; simp
    have hqB : q ∈ dipoleBoundary p q := by rw [← Finset.mem_coe, coe_dipoleBoundary]; simp
    have hwf := DFunLike.congr_fun h0 (nodeRestrict (dipoleBoundary p q) (euclidDeltaVec 𝕜 p))
    rw [dtnMap_dipoleBoundary_apply repairedExampleOrientation hpos hpq hsub, zero_apply] at hwf
    have hval := congr_fun (congrArg WithLp.ofLp hwf) ⟨p, hpB⟩
    have hin : ⟪w, nodeRestrict (dipoleBoundary p q) (euclidDeltaVec 𝕜 p)⟫_𝕜 = 1 := by
      rw [inner_nodeRestrict_left, inner_sub_left, inner_euclidDeltaVec_left,
        inner_euclidDeltaVec_left, nodeZeroExt_apply_of_mem _ hpB, nodeRestrict_apply,
        euclidDeltaVec_apply_self, nodeZeroExt_apply_of_mem _ hqB, nodeRestrict_apply,
        euclidDeltaVec_apply_of_ne 𝕜 hpq.symm, sub_zero]
    rwa [WithLp.ofLp_smul, Pi.smul_apply, hσ_eff, hin, mul_one,
      show w ⟨p, hpB⟩ = 1 by simp [w, euclidDeltaVec_apply_of_ne 𝕜 hpq],
      smul_eq_mul, mul_one, WithLp.ofLp_zero, Pi.zero_apply] at hval
  exact ⟨hpq, hsub, inferInstance, connected_repairedExampleGraph, isUnit_one, hpos,
    hσ_eff, hr_eff, hΛ_ne⟩
end SeriesNonVacuityWitness

end Papers.arxiv_2210_05761
