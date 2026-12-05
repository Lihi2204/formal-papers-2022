module

/- Source paper attribution (adapted work):
   Adapted from: Slava Naprienko, "Integrability of the Six-Vertex Model and the Yang-Baxter
   Groupoid", arXiv:2210.14883 (v1), https://arxiv.org/abs/2210.14883.
   Copyright (c) 2022 Slava Naprienko, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the preprint; no endorsement by
   the original author is implied.
-/

public import «Papers».arxiv_2210_14883.SixVertexYBE

/-!
# The Non-Free-Fermionic Yang-Baxter Groupoid and Parametrized Yang-Baxter Equation

This module formalizes the projective Yang-Baxter composition on $\mathbb{P}(S^\times)$ and
$\mathbb{P}(S_{\mathrm{nff}})$, the construction of the non-free-fermionic groupoid
$G_{\mathrm{nff}}$, two-way quasiassociativity of projective Yang-Baxter composition, and the main
parametrized Yang-Baxter theorem $[[\pi(g), \pi(g * h), \pi(h)]] = 0$ (`arXiv:2210.14883v1`,
Sections 1, 4.2, and Appendix B) under standard Lean axioms:
1. Projective Yang-Baxter composition on $\mathbb{P}(S^\times)$ and
   $\mathbb{P}(S_{\mathrm{nff}})$ (`SixVertex.projYbComposeSTimes?`,
   `SixVertex.projYbComposeNff?`), self-inverse undefinedness
   (`SixVertex.projYbComposeSTimes?_self_inv_eq_none`,
   `SixVertex.projYbComposeNff?_self_inv_eq_none`), and their invertible magmoid structures
   (`SixVertex.projSixVertexSTimesInvertibleMagmoid`,
   `SixVertex.projSixVertexNffInvertibleMagmoid`).
2. Exact weight-level associativity of `ybComposeMat` (`SixVertex.ybComposeMat_assoc`) and two-way
   quasiassociativity on $\mathbb{P}(S^\times)$ and $\mathbb{P}(S_{\mathrm{nff}})$
   (`SixVertex.isQuasiassociative_projSixVertexSTimesInvertibleMagmoid`,
   `SixVertex.isQuasiassociative_projSixVertexNffInvertibleMagmoid`).
3. The non-free-fermionic groupoid carrier `SixVertex.NffGroupoidElem`, partial multiplication
   `SixVertex.nffMul?`, inversion `SixVertex.nffInv`, lifting map `SixVertex.nffLift`,
   invertible magmoid structure (`SixVertex.nffInvertibleMagmoid`), quasiassociativity
   (`SixVertex.isQuasiassociative_nffInvertibleMagmoid`), and the parametrized Yang-Baxter theorem
   with representative-independence (`SixVertex.isSolution_nffLift_mul?`,
   `SixVertex.isSolution_of_nffMul?_reps`, `SixVertex.isSolution_of_nffMul?_section`).

Concrete $\mathbb{C}$ boundary witnesses and refutations of total associativity live in the
sibling module `GroupoidBoundary`.

## Main declarations

* `SixVertex.IsProjSixVertexSolution`, `SixVertex.projSixVertexS_unique_solution`,
  `SixVertex.projYbComposeSTimes?`, `SixVertex.projYbComposeSTimes?_self_inv_eq_none`,
  `SixVertex.projYbComposeNff?`, `SixVertex.projYbComposeNff?_self_inv_eq_none`,
  `SixVertex.projSixVertexSTimesInvertibleMagmoid`,
  `SixVertex.projSixVertexNffInvertibleMagmoid`.
* `SixVertex.ybComposeMat_assoc`,
  `SixVertex.isQuasiassociative_projSixVertexSTimesInvertibleMagmoid`,
  `SixVertex.isQuasiassociative_projSixVertexNffInvertibleMagmoid`.
* `SixVertex.NffGroupoidElem`, `SixVertex.nffDom`, `SixVertex.nffRan`, `SixVertex.nffInv`,
  `SixVertex.nffMul?`, `SixVertex.nffLift`, `SixVertex.nffInvertibleMagmoid`,
  `SixVertex.nffMul?_assoc_of_defined`, `SixVertex.nffMul?_assoc_of_defined_right`,
  `SixVertex.isQuasiassociative_nffInvertibleMagmoid`, `SixVertex.isSolution_nffLift_mul?`,
  `SixVertex.exists_unit_smul_nffLift_of_mk_eq`, `SixVertex.isSolution_of_nffMul?_reps`,
  `SixVertex.isSolution_of_nffMul?_section`.

## Source correspondence

* Section 4, projective composition (lines 542–547) and Appendix B (lines 753–774):
  `SixVertex.projYbComposeSTimes?`, `SixVertex.projYbComposeSTimes?_self_inv_eq_none`,
  `SixVertex.projYbComposeNff?_self_inv_eq_none`, `SixVertex.projSixVertexSTimesInvertibleMagmoid`,
  `SixVertex.projSixVertexNffInvertibleMagmoid`.
* Section 4.2, Lemma 4.4 (`\label{lem:associativity}`, lines 620–652) and Corollary 4.5
  (lines 658–669): `SixVertex.ybComposeMat_assoc`,
  `SixVertex.isQuasiassociative_projSixVertexSTimesInvertibleMagmoid`,
  `SixVertex.isQuasiassociative_projSixVertexNffInvertibleMagmoid`, `SixVertex.NffGroupoidElem`,
  `SixVertex.nffInvertibleMagmoid`, `SixVertex.nffMul?_assoc_of_defined`,
  `SixVertex.isQuasiassociative_nffInvertibleMagmoid`.
* Section 1 unnumbered Theorem (lines 61–67) and Section 4.2, Theorem 4.6 (lines 671–678):
  `SixVertex.nffLift`, `SixVertex.isSolution_nffLift_mul?`,
  `SixVertex.isSolution_of_nffMul?_reps`, `SixVertex.isSolution_of_nffMul?_section`.

## Formalization notes

* Section 4.2, lines 610–669 (`arXiv:2210.14883v1`): the definition of $*$ on $G_{\mathrm{nff}}$
  states that $(u, \Delta(u)) * (v, \Delta(v))$ is defined whenever $\Delta(u) = \Delta(v^{-1})$
  (except at $v = u^{-1}$, where $[u * u^{-1}] = [I]$), and Lemma 4.4 / Corollary 4.5 deduce that
  $G_{\mathrm{nff}}$ is closed under composition and forms a groupoid. Over $\mathbb{C}$, the
  non-free-fermionic locus $S_{\mathrm{nff}}$ is Zariski-open in the $\Delta$-fibers and is not
  closed under `ybComposeMat` (boundary witnesses and refutations are formalized in
  `GroupoidBoundary`). Defining `nffMul?` on the locus where the YBE composition lies in
  $G_{\mathrm{nff}}$ (following line 546) preserves the full invertible magmoid structure
  (`SixVertex.nffInvertibleMagmoid`), two-way quasiassociativity on all defined triples
  (`SixVertex.isQuasiassociative_nffInvertibleMagmoid`), and the parametrized Yang-Baxter equation
  (`SixVertex.isSolution_nffLift_mul?`, `SixVertex.isSolution_of_nffMul?_reps`).
-/

open scoped MatrixGroups TensorProduct

@[expose] public section

namespace Papers.arxiv_2210_14883.SixVertex

open Papers.arxiv_2210_14883.YangBaxter

/-! ### 1. Projective Yang-Baxter Composition -/

section ProjectiveComposition

variable {K : Type*} [Field K]

private lemma coe_mul_scalar (u : GL (Fin 4) K) (c : Kˣ) :
    (u * Matrix.GeneralLinearGroup.scalar (Fin 4) c).1 = c.1 • u.1 := by
  ext i j; simp [mul_comm]

private lemma mk_out_eq (p : PGL(4, K)) :
    Matrix.ProjGenLinGroup.mk (Quotient.out p) = p :=
  Quotient.out_eq p

theorem projSixVertexSTimes_subset_projSixVertexS {p : PGL(4, K)}
    (hp : p ∈ ProjSixVertexSTimes K) : p ∈ ProjSixVertexS K :=
  let ⟨u, hu, hmk⟩ := hp; ⟨u, hu.1, hmk⟩

theorem projSixVertexNff_subset_projSixVertexSTimes {p : PGL(4, K)}
    (hp : p ∈ ProjSixVertexNff K) : p ∈ ProjSixVertexSTimes K :=
  let ⟨u, hu, hmk⟩ := hp; ⟨u, hu.1, hmk⟩

theorem inv_mem_projSixVertexS {p : PGL(4, K)} (hp : p ∈ ProjSixVertexS K) :
    p⁻¹ ∈ ProjSixVertexS K := by
  rcases hp with ⟨u, hu, rfl⟩
  rw [← map_inv, mk_mem_projSixVertexS_iff]
  exact inv_mem_sixVertexS hu

theorem inv_mem_projSixVertexSTimes {p : PGL(4, K)} (hp : p ∈ ProjSixVertexSTimes K) :
    p⁻¹ ∈ ProjSixVertexSTimes K := by
  rcases hp with ⟨u, hu, rfl⟩
  rw [← map_inv, mk_mem_projSixVertexSTimes_iff]
  exact inv_mem_sixVertexSTimes hu

theorem inv_mem_projSixVertexNff {p : PGL(4, K)} (hp : p ∈ ProjSixVertexNff K) :
    p⁻¹ ∈ ProjSixVertexNff K := by
  rcases hp with ⟨u, hu, rfl⟩
  rw [← map_inv, mk_mem_projSixVertexNff_iff]
  exact inv_mem_sixVertexNff hu

theorem out_mem_sixVertexSTimes {p : PGL(4, K)} (hp : p ∈ ProjSixVertexSTimes K) :
    Quotient.out p ∈ SixVertexSTimes K := by
  rw [← mk_mem_projSixVertexSTimes_iff, mk_out_eq]
  exact hp

/-- Projective Yang-Baxter solution predicate on $\mathrm{PGL}_4(K)$:
$[[u, w, v]] = 0$ for representatives of $p, r, q$. -/
def IsProjSixVertexSolution (p r q : PGL(4, K)) : Prop :=
  IsSolution (matToEnd K (Quotient.out p).1) (matToEnd K (Quotient.out r).1)
    (matToEnd K (Quotient.out q).1)

private lemma matToEnd_out_mk (u : GL (Fin 4) K) :
    ∃ c : Kˣ,
      matToEnd K u.1 = c.1 • matToEnd K (Quotient.out (Matrix.ProjGenLinGroup.mk u)).1 := by
  obtain ⟨c, hc⟩ :=
    Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp (mk_out_eq (Matrix.ProjGenLinGroup.mk u))
  refine ⟨c, ?_⟩
  conv_lhs => rw [← hc]
  rw [coe_mul_scalar, _root_.map_smul]

@[simp, grind =] theorem isProjSixVertexSolution_mk_iff {u w v : GL (Fin 4) K} :
    IsProjSixVertexSolution (Matrix.ProjGenLinGroup.mk u) (Matrix.ProjGenLinGroup.mk w)
      (Matrix.ProjGenLinGroup.mk v) ↔
      IsSolution (matToEnd K u.1) (matToEnd K w.1) (matToEnd K v.1) := by
  unfold IsProjSixVertexSolution
  obtain ⟨cu, hcu⟩ := matToEnd_out_mk u
  obtain ⟨cw, hcw⟩ := matToEnd_out_mk w
  obtain ⟨cv, hcv⟩ := matToEnd_out_mk v
  rw [hcu, hcw, hcv, isSolution_units_smul_left_iff,
    isSolution_units_smul_middle_iff, isSolution_units_smul_right_iff]

/-- Uniqueness of solutions in $\mathbb{P}(S)$ to the projective Yang-Baxter equation. -/
theorem projSixVertexS_unique_solution {p q r₁ r₂ : {p : PGL(4, K) // p ∈ ProjSixVertexS K}}
    (h1 : IsProjSixVertexSolution p.1 r₁.1 q.1) (h2 : IsProjSixVertexSolution p.1 r₂.1 q.1) :
    r₁ = r₂ := by
  rcases p with ⟨p, u, hu, rfl⟩
  rcases q with ⟨q, v, hv, rfl⟩
  rcases r₁ with ⟨r₁, w₁, hw₁, rfl⟩
  rcases r₂ with ⟨r₂, w₂, hw₂, rfl⟩
  rw [isProjSixVertexSolution_mk_iff] at h1 h2
  obtain ⟨_, c₁, hc₁⟩ := (isSolution_sixVertexS_iff_compose hu hw₁ hv).mp h1
  obtain ⟨_, c₂, hc₂⟩ := (isSolution_sixVertexS_iff_compose hu hw₂ hv).mp h2
  apply Subtype.ext; rw [Matrix.ProjGenLinGroup.mk_eq_mk_iff]
  refine ⟨c₁⁻¹ * c₂, ?_⟩
  apply Units.ext
  rw [coe_mul_scalar, hc₁, hc₂]
  simp [smul_smul, mul_right_comm]

/-- Six-fold symmetry of `IsProjSixVertexSolution` on $\mathrm{PGL}_4(K)$. -/
theorem isProjSixVertexSolution_iff_right_inv (p r q : PGL(4, K)) :
    IsProjSixVertexSolution p r q ↔ IsProjSixVertexSolution r p q⁻¹ := by
  induction p using Matrix.ProjGenLinGroup.induction_on with | mk u =>
  induction r using Matrix.ProjGenLinGroup.induction_on with | mk w =>
  induction q using Matrix.ProjGenLinGroup.induction_on with | mk v =>
  rw [← map_inv, isProjSixVertexSolution_mk_iff, isProjSixVertexSolution_mk_iff]
  have h := isSolution_units_iff_right_inv (glToAut K u) (glToAut K w) (glToAut K v)
  simpa [coe_glToAut, ← map_inv] using h

theorem isProjSixVertexSolution_iff_left_inv (p r q : PGL(4, K)) :
    IsProjSixVertexSolution p r q ↔ IsProjSixVertexSolution p⁻¹ q r := by
  induction p using Matrix.ProjGenLinGroup.induction_on with | mk u =>
  induction r using Matrix.ProjGenLinGroup.induction_on with | mk w =>
  induction q using Matrix.ProjGenLinGroup.induction_on with | mk v =>
  rw [← map_inv, isProjSixVertexSolution_mk_iff, isProjSixVertexSolution_mk_iff]
  have h := isSolution_units_iff_left_inv (glToAut K u) (glToAut K w) (glToAut K v)
  simpa [coe_glToAut, ← map_inv] using h

theorem isProjSixVertexSolution_iff_inv_rev (p r q : PGL(4, K)) :
    IsProjSixVertexSolution p r q ↔ IsProjSixVertexSolution q⁻¹ r⁻¹ p⁻¹ := by
  induction p using Matrix.ProjGenLinGroup.induction_on with | mk u =>
  induction r using Matrix.ProjGenLinGroup.induction_on with | mk w =>
  induction q using Matrix.ProjGenLinGroup.induction_on with | mk v =>
  rw [← map_inv, ← map_inv, ← map_inv, isProjSixVertexSolution_mk_iff,
    isProjSixVertexSolution_mk_iff]
  have h := isSolution_units_iff_inv_rev (glToAut K u) (glToAut K w) (glToAut K v)
  simpa [coe_glToAut, ← map_inv] using h

private lemma isProjSixVertexSolution_self_one_inv (p : PGL(4, K)) :
    IsProjSixVertexSolution p (1 : PGL(4, K)) p⁻¹ := by
  rw [isProjSixVertexSolution_iff_right_inv, @inv_inv (PGL(4, K)) _ p]
  induction p using Matrix.ProjGenLinGroup.induction_on with | mk u =>
  rw [show (1 : PGL(4, K)) = Matrix.ProjGenLinGroup.mk 1 from (map_one _).symm,
    isProjSixVertexSolution_mk_iff]
  simp [isSolution_one_left]

theorem one_mem_projSixVertexS : (1 : PGL(4, K)) ∈ ProjSixVertexS K := by
  rw [show (1 : PGL(4, K)) = Matrix.ProjGenLinGroup.mk 1 from (map_one _).symm,
    mk_mem_projSixVertexS_iff]
  exact one_mem_sixVertexS

theorem one_notMem_projSixVertexSTimes : (1 : PGL(4, K)) ∉ ProjSixVertexSTimes K := by
  rw [show (1 : PGL(4, K)) = Matrix.ProjGenLinGroup.mk 1 from (map_one _).symm,
    mk_mem_projSixVertexSTimes_iff]
  exact one_notMem_sixVertexSTimes

theorem one_notMem_projSixVertexNff : (1 : PGL(4, K)) ∉ ProjSixVertexNff K := by
  rw [show (1 : PGL(4, K)) = Matrix.ProjGenLinGroup.mk 1 from (map_one _).symm,
    mk_mem_projSixVertexNff_iff]
  intro h
  exact h.1.2.1 (by simp [wB1])

/-- Partial Yang-Baxter composition on $\mathbb{P}(S^\times)$. -/
noncomputable def projYbComposeSTimes?
    (p q : {p : PGL(4, K) // p ∈ ProjSixVertexSTimes K}) :
    Option {p : PGL(4, K) // p ∈ ProjSixVertexSTimes K} := by
  classical
  exact if h : ∃ r : {p : PGL(4, K) // p ∈ ProjSixVertexSTimes K},
    IsProjSixVertexSolution p.1 r.1 q.1 then some h.choose else none

@[simp, grind =] theorem projYbComposeSTimes?_eq_some_iff
    {p q r : {p : PGL(4, K) // p ∈ ProjSixVertexSTimes K}} :
    projYbComposeSTimes? p q = some r ↔ IsProjSixVertexSolution p.1 r.1 q.1 := by
  classical
  unfold projYbComposeSTimes?; split_ifs with h
  · refine ⟨fun heq ↦ Option.some.inj heq ▸ h.choose_spec, fun hr ↦ congrArg some ?_⟩
    have huniq := projSixVertexS_unique_solution
      (p := ⟨p.1, projSixVertexSTimes_subset_projSixVertexS p.2⟩)
      (q := ⟨q.1, projSixVertexSTimes_subset_projSixVertexS q.2⟩)
      (r₁ := ⟨h.choose.1, projSixVertexSTimes_subset_projSixVertexS h.choose.2⟩)
      (r₂ := ⟨r.1, projSixVertexSTimes_subset_projSixVertexS r.2⟩)
      h.choose_spec hr
    exact Subtype.ext (Subtype.mk.inj huniq)
  · exact ⟨by simp, fun hr ↦ False.elim (h ⟨r, hr⟩)⟩

/-- Self-inverse composition $[u] * [u]^{-1}$ is undefined in $\mathbb{P}(S^\times)$
(`ybgroupoid.tex` lines 546 and 757) because $[I] \notin \mathbb{P}(S^\times)$. -/
@[simp, grind =] theorem projYbComposeSTimes?_self_inv_eq_none
    (p : {p : PGL(4, K) // p ∈ ProjSixVertexSTimes K}) :
    projYbComposeSTimes? p ⟨p.1⁻¹, inv_mem_projSixVertexSTimes p.2⟩ = none := by
  cases h : projYbComposeSTimes? p ⟨p.1⁻¹, inv_mem_projSixVertexSTimes p.2⟩ with
  | none => rfl
  | some r =>
    exfalso
    have hsol := projYbComposeSTimes?_eq_some_iff.mp h
    have hr1 := projSixVertexS_unique_solution
      (p := ⟨p.1, projSixVertexSTimes_subset_projSixVertexS p.2⟩)
      (q := ⟨p.1⁻¹, projSixVertexSTimes_subset_projSixVertexS
        (inv_mem_projSixVertexSTimes p.2)⟩)
      (r₁ := ⟨r.1, projSixVertexSTimes_subset_projSixVertexS r.2⟩)
      (r₂ := ⟨(1 : PGL(4, K)), one_mem_projSixVertexS⟩)
      hsol (isProjSixVertexSolution_self_one_inv p.1)
    exact one_notMem_projSixVertexSTimes ((congrArg Subtype.val hr1) ▸ r.2)

/-- Projective inversion on $\mathbb{P}(S^\times)$. -/
def projSTimesInv (p : {p : PGL(4, K) // p ∈ ProjSixVertexSTimes K}) :
    {p : PGL(4, K) // p ∈ ProjSixVertexSTimes K} :=
  ⟨p.1⁻¹, inv_mem_projSixVertexSTimes p.2⟩

/-- Appendix B: $\mathbb{P}(S^\times)$ equipped with projective Yang-Baxter composition and
inversion forms an `InvertibleMagmoid`. -/
noncomputable def projSixVertexSTimesInvertibleMagmoid :
    InvertibleMagmoid {p : PGL(4, K) // p ∈ ProjSixVertexSTimes K} where
  mul? := projYbComposeSTimes?
  inv := projSTimesInv
  inv_inv p := Subtype.ext (inv_inv p.1)
  mul?_inv_rev {p q r} h := by
    rw [projYbComposeSTimes?_eq_some_iff] at h ⊢
    exact (isProjSixVertexSolution_iff_inv_rev p.1 r.1 q.1).mp h
  mul?_cancel_right {p q r} h := by
    rw [projYbComposeSTimes?_eq_some_iff] at h ⊢
    exact (isProjSixVertexSolution_iff_right_inv p.1 r.1 q.1).mp h
  mul?_cancel_left {p q r} h := by
    rw [projYbComposeSTimes?_eq_some_iff] at h ⊢
    exact (isProjSixVertexSolution_iff_left_inv p.1 r.1 q.1).mp h

/-- Partial Yang-Baxter composition on $\mathbb{P}(S_{\mathrm{nff}})$. -/
noncomputable def projYbComposeNff?
    (p q : {p : PGL(4, K) // p ∈ ProjSixVertexNff K}) :
    Option {p : PGL(4, K) // p ∈ ProjSixVertexNff K} := by
  classical
  exact if h : ∃ r : {p : PGL(4, K) // p ∈ ProjSixVertexNff K},
    IsProjSixVertexSolution p.1 r.1 q.1 then some h.choose else none

@[simp, grind =] theorem projYbComposeNff?_eq_some_iff
    {p q r : {p : PGL(4, K) // p ∈ ProjSixVertexNff K}} :
    projYbComposeNff? p q = some r ↔ IsProjSixVertexSolution p.1 r.1 q.1 := by
  classical
  unfold projYbComposeNff?; split_ifs with h
  · refine ⟨fun heq ↦ Option.some.inj heq ▸ h.choose_spec, fun hr ↦ congrArg some ?_⟩
    have huniq := projSixVertexS_unique_solution
      (p := ⟨p.1, projSixVertexSTimes_subset_projSixVertexS
        (projSixVertexNff_subset_projSixVertexSTimes p.2)⟩)
      (q := ⟨q.1, projSixVertexSTimes_subset_projSixVertexS
        (projSixVertexNff_subset_projSixVertexSTimes q.2)⟩)
      (r₁ := ⟨h.choose.1, projSixVertexSTimes_subset_projSixVertexS
        (projSixVertexNff_subset_projSixVertexSTimes h.choose.2)⟩)
      (r₂ := ⟨r.1, projSixVertexSTimes_subset_projSixVertexS
        (projSixVertexNff_subset_projSixVertexSTimes r.2)⟩)
      h.choose_spec hr
    exact Subtype.ext (Subtype.mk.inj huniq)
  · exact ⟨by simp, fun hr ↦ False.elim (h ⟨r, hr⟩)⟩

/-- Self-inverse composition $[u] * [u]^{-1}$ is undefined in $\mathbb{P}(S_{\mathrm{nff}})$
(`ybgroupoid.tex` lines 546 and 757) because $[I] \notin \mathbb{P}(S_{\mathrm{nff}})$. -/
@[simp, grind =] theorem projYbComposeNff?_self_inv_eq_none
    (p : {p : PGL(4, K) // p ∈ ProjSixVertexNff K}) :
    projYbComposeNff? p ⟨p.1⁻¹, inv_mem_projSixVertexNff p.2⟩ = none := by
  cases h : projYbComposeNff? p ⟨p.1⁻¹, inv_mem_projSixVertexNff p.2⟩ with
  | none => rfl
  | some r =>
    exfalso
    have hsol := projYbComposeNff?_eq_some_iff.mp h
    have hr1 := projSixVertexS_unique_solution
      (p := ⟨p.1, projSixVertexSTimes_subset_projSixVertexS
        (projSixVertexNff_subset_projSixVertexSTimes p.2)⟩)
      (q := ⟨p.1⁻¹, projSixVertexSTimes_subset_projSixVertexS
        (projSixVertexNff_subset_projSixVertexSTimes (inv_mem_projSixVertexNff p.2))⟩)
      (r₁ := ⟨r.1, projSixVertexSTimes_subset_projSixVertexS
        (projSixVertexNff_subset_projSixVertexSTimes r.2)⟩)
      (r₂ := ⟨(1 : PGL(4, K)), one_mem_projSixVertexS⟩)
      hsol (isProjSixVertexSolution_self_one_inv p.1)
    exact one_notMem_projSixVertexNff ((congrArg Subtype.val hr1) ▸ r.2)

/-- Projective inversion on $\mathbb{P}(S_{\mathrm{nff}})$. -/
def projNffInv (p : {p : PGL(4, K) // p ∈ ProjSixVertexNff K}) :
    {p : PGL(4, K) // p ∈ ProjSixVertexNff K} :=
  ⟨p.1⁻¹, inv_mem_projSixVertexNff p.2⟩

/-- $\mathbb{P}(S_{\mathrm{nff}})$ equipped with projective Yang-Baxter composition and inversion
forms an `InvertibleMagmoid`. -/
noncomputable def projSixVertexNffInvertibleMagmoid :
    InvertibleMagmoid {p : PGL(4, K) // p ∈ ProjSixVertexNff K} where
  mul? := projYbComposeNff?
  inv := projNffInv
  inv_inv p := Subtype.ext (inv_inv p.1)
  mul?_inv_rev {p q r} h := by
    rw [projYbComposeNff?_eq_some_iff] at h ⊢
    exact (isProjSixVertexSolution_iff_inv_rev p.1 r.1 q.1).mp h
  mul?_cancel_right {p q r} h := by
    rw [projYbComposeNff?_eq_some_iff] at h ⊢
    exact (isProjSixVertexSolution_iff_right_inv p.1 r.1 q.1).mp h
  mul?_cancel_left {p q r} h := by
    rw [projYbComposeNff?_eq_some_iff] at h ⊢
    exact (isProjSixVertexSolution_iff_left_inv p.1 r.1 q.1).mp h

end ProjectiveComposition

/-! ### 2. Weight-Level Associativity of `ybComposeMat` -/

section WeightAssociativity

variable {K : Type*} [Field K]

/-- Lemma 4.4 (weight-level associativity): for $u, v, w \in S$ satisfying the pairwise
Yang-Baxter composability conditions such that `ybComposeMat u.1 v.1` and `ybComposeMat v.1 w.1`
have non-zero top-left corner weight $a_1$, `ybComposeMat (ybComposeMat u.1 v.1) w.1` equals
`ybComposeMat u.1 (ybComposeMat v.1 w.1)`. -/
theorem ybComposeMat_assoc {u v w : GL (Fin 4) K}
    (hu : u ∈ SixVertexS K) (hv : v ∈ SixVertexS K) (hw : w ∈ SixVertexS K)
    (huv : IsYBComposableWeights u.1 v.1) (hvw : IsYBComposableWeights v.1 w.1)
    (ha1_uv : wA1 (ybComposeMat u.1 v.1) ≠ 0)
    (ha1_vw : wA1 (ybComposeMat v.1 w.1) ≠ 0) :
    ybComposeMat (ybComposeMat u.1 v.1) w.1 = ybComposeMat u.1 (ybComposeMat v.1 w.1) := by
  have ha1u := wA1_ne_zero_of_mem_sixVertexS hu
  have ha1v := wA1_ne_zero_of_mem_sixVertexS hv
  have ha1w := wA1_ne_zero_of_mem_sixVertexS hw
  have hdu1 := mul_wA1_dualMat ha1u
  have hdv1 := mul_wA1_dualMat ha1v
  have hdw1 := mul_wA1_dualMat ha1w
  have hb1_uv_alt := wB1_ybComposeMat_alt huv
  have hb2_vw_alt := wB2_ybComposeMat_alt hvw
  apply (isSixVertexMat_ybComposeMat _ _).ext (isSixVertexMat_ybComposeMat _ _)
  · simp only [wA1_ybComposeMat, wB1_ybComposeMat, wB2_ybComposeMat]; ring
  · simp only [wA2_ybComposeMat, hb1_uv_alt, hb2_vw_alt]; ring
  · apply mul_left_cancel₀ ha1_uv
    have hduv1 := mul_wA1_dualMat ha1_uv
    simp only [wA1_ybComposeMat, wB1_ybComposeMat] at hduv1 ⊢
    have hduv1' : (wA1 u.1 * wA1 v.1 - wB1 v.1 * wB2 u.1) *
        wA1 (dualMat (ybComposeMat u.1 v.1)) =
        wC1 u.1 * wC1 v.1 * (wC2 u.1 * wC2 v.1) -
          (wA1 (dualMat u.1) * wB1 v.1 + wA1 v.1 * wB1 u.1) *
            wB2 (ybComposeMat u.1 v.1) := by
      simpa [wA1_ybComposeMat, wB1_ybComposeMat, wC1_ybComposeMat, wC2_ybComposeMat] using hduv1
    have hb2_uv : wB2 (ybComposeMat u.1 v.1) =
        wA1 (dualMat v.1) * wB2 u.1 + wA1 u.1 * wB2 v.1 := wB2_ybComposeMat u.1 v.1
    linear_combination wB1 w.1 * hduv1' -
      wB1 w.1 * (wA1 (dualMat u.1) * wB1 v.1 + wA1 v.1 * wB1 u.1) * hb2_uv -
      wB1 w.1 * (wC1 v.1 * wC2 v.1) * hdu1 -
      wB1 w.1 * (wA1 u.1 * wA1 (dualMat u.1) + wB1 u.1 * wB2 u.1) * hdv1
  · apply mul_left_cancel₀ ha1_vw
    have hdvw1 := mul_wA1_dualMat ha1_vw
    simp only [wA1_ybComposeMat, wB2_ybComposeMat] at hdvw1 ⊢
    have hdvw1' : (wA1 v.1 * wA1 w.1 - wB1 w.1 * wB2 v.1) *
        wA1 (dualMat (ybComposeMat v.1 w.1)) =
        wC1 v.1 * wC1 w.1 * (wC2 v.1 * wC2 w.1) -
          wB1 (ybComposeMat v.1 w.1) *
            (wA1 (dualMat w.1) * wB2 v.1 + wA1 v.1 * wB2 w.1) := by
      simpa [wA1_ybComposeMat, wB2_ybComposeMat, wC1_ybComposeMat, wC2_ybComposeMat] using hdvw1
    have hb1_vw : wB1 (ybComposeMat v.1 w.1) =
        wA1 (dualMat v.1) * wB1 w.1 + wA1 w.1 * wB1 v.1 := wB1_ybComposeMat v.1 w.1
    linear_combination -wB2 u.1 * hdvw1' +
      wB2 u.1 * (wA1 (dualMat w.1) * wB2 v.1 + wA1 v.1 * wB2 w.1) * hb1_vw +
      wB2 u.1 * (wC1 w.1 * wC2 w.1) * hdv1 +
      wB2 u.1 * (wA1 v.1 * wA1 (dualMat v.1) + wB1 v.1 * wB2 v.1) * hdw1
  · simp only [wC1_ybComposeMat]; ring
  · simp only [wC2_ybComposeMat]; ring

private lemma isProjSixVertexSolution_assoc_left [NeZero (2 : K)]
    {p q r pq qr pqr : PGL(4, K)}
    (hp : p ∈ ProjSixVertexSTimes K) (hq : q ∈ ProjSixVertexSTimes K)
    (hr : r ∈ ProjSixVertexSTimes K) (hpq_mem : pq ∈ ProjSixVertexSTimes K)
    (hqr_mem : qr ∈ ProjSixVertexSTimes K) (hpqr_mem : pqr ∈ ProjSixVertexSTimes K)
    (hsol_pq : IsProjSixVertexSolution p pq q)
    (hsol_qr : IsProjSixVertexSolution q qr r)
    (hsol_pqr : IsProjSixVertexSolution pq pqr r) :
    IsProjSixVertexSolution p pqr qr := by
  have hup := out_mem_sixVertexSTimes hp
  have hvq := out_mem_sixVertexSTimes hq
  have hwr := out_mem_sixVertexSTimes hr
  have hwpq := out_mem_sixVertexSTimes hpq_mem
  have hwqr := out_mem_sixVertexSTimes hqr_mem
  have hwpqr := out_mem_sixVertexSTimes hpqr_mem
  obtain ⟨huv, c₁, hc₁⟩ :=
    (isSolution_sixVertexS_iff_compose hup.1 hwpq.1 hvq.1).mp hsol_pq
  obtain ⟨hvw, c₂, hc₂⟩ :=
    (isSolution_sixVertexS_iff_compose hvq.1 hwqr.1 hwr.1).mp hsol_qr
  obtain ⟨_, c₃, hc₃⟩ :=
    (isSolution_sixVertexS_iff_compose hwpq.1 hwpqr.1 hwr.1).mp hsol_pqr
  have ha1_uv : wA1 (ybComposeMat (Quotient.out p).1 (Quotient.out q).1) ≠ 0 := by
    have h := wA1_ne_zero_of_mem_sixVertexS hwpq.1
    rw [hc₁, wA1_smul, smul_eq_mul] at h
    exact right_ne_zero_of_mul h
  have ha1_vw : wA1 (ybComposeMat (Quotient.out q).1 (Quotient.out r).1) ≠ 0 := by
    have h := wA1_ne_zero_of_mem_sixVertexS hwqr.1
    rw [hc₂, wA1_smul, smul_eq_mul] at h
    exact right_ne_zero_of_mul h
  have hassoc := ybComposeMat_assoc hup.1 hvq.1 hwr.1 huv hvw ha1_uv ha1_vw
  have hd_u_vinv : deltaPair (Quotient.out p).1 =
      deltaPair ((Quotient.out q)⁻¹ : GL (Fin 4) K).1 :=
    (((isSolution_sixVertexSTimes_tfae hup hwpq hvq).out 1 2 rfl rfl).mp hsol_pq).1
  have hd_vinv_qrinv : deltaPair ((Quotient.out q)⁻¹ : GL (Fin 4) K).1 =
      deltaPair ((Quotient.out qr)⁻¹ : GL (Fin 4) K).1 :=
    (((isSolution_sixVertexSTimes_tfae hvq hwqr hwr).out 1 4 rfl rfl).mp hsol_qr).1
  have hcomp_u_qr : IsYBComposableWeights (Quotient.out p).1 (Quotient.out qr).1 :=
    (isYBComposableWeights_iff_deltaPair_inv hup hwqr).mpr (hd_u_vinv.trans hd_vinv_qrinv)
  change IsSolution (matToEnd K (Quotient.out p).1)
    (matToEnd K (Quotient.out pqr).1) (matToEnd K (Quotient.out qr).1)
  rw [isSolution_sixVertexS_iff_compose hup.1 hwpqr.1 hwqr.1]
  refine ⟨hcomp_u_qr, c₃ * c₁ * c₂⁻¹, ?_⟩
  rw [hc₃, hc₁, ybComposeMat_smul_left, hassoc, hc₂, ybComposeMat_smul_right]
  simp [smul_smul, mul_assoc]

private lemma projYbComposeSTimes?_assoc_left [NeZero (2 : K)]
    {p q r pq qr pqr : {p : PGL(4, K) // p ∈ ProjSixVertexSTimes K}}
    (hpq : projYbComposeSTimes? p q = some pq)
    (hqr : projYbComposeSTimes? q r = some qr)
    (hpqr : projYbComposeSTimes? pq r = some pqr) :
    projYbComposeSTimes? p qr = some pqr :=
  projYbComposeSTimes?_eq_some_iff.mpr <|
    isProjSixVertexSolution_assoc_left p.2 q.2 r.2 pq.2 qr.2 pqr.2
      (projYbComposeSTimes?_eq_some_iff.mp hpq)
      (projYbComposeSTimes?_eq_some_iff.mp hqr)
      (projYbComposeSTimes?_eq_some_iff.mp hpqr)

private lemma projYbComposeSTimes?_assoc_right [NeZero (2 : K)]
    {p q r pq qr pqr : {p : PGL(4, K) // p ∈ ProjSixVertexSTimes K}}
    (hpq : projYbComposeSTimes? p q = some pq)
    (hqr : projYbComposeSTimes? q r = some qr)
    (hpqr : projYbComposeSTimes? p qr = some pqr) :
    projYbComposeSTimes? pq r = some pqr := by
  let M := projSixVertexSTimesInvertibleMagmoid (K := K)
  have h1 : M.mul? (M.inv r) (M.inv q) = some (M.inv qr) := M.mul?_inv_rev hqr
  have h2 : M.mul? (M.inv q) (M.inv p) = some (M.inv pq) := M.mul?_inv_rev hpq
  have h3 : M.mul? (M.inv qr) (M.inv p) = some (M.inv pqr) := M.mul?_inv_rev hpqr
  have h4 := projYbComposeSTimes?_assoc_left h1 h2 h3
  have h5 := M.mul?_inv_rev h4
  rw [M.inv_inv, M.inv_inv, M.inv_inv] at h5
  exact h5

/-- Two-way quasiassociativity of projective Yang-Baxter composition on $\mathbb{P}(S^\times)$
when $\mathrm{char}(K) \neq 2$: whenever $p * q$ and $q * r$ are defined in $\mathbb{P}(S^\times)$,
$(p * q) * r$ is defined if and only if $p * (q * r)$ is defined, and the two partial products
coincide. -/
theorem isQuasiassociative_projSixVertexSTimesInvertibleMagmoid [NeZero (2 : K)] :
    (projSixVertexSTimesInvertibleMagmoid (K := K)).toMagmoid.IsQuasiassociative := by
  rw [YangBaxter.Magmoid.isQuasiassociative_iff_bind_eq]
  intro p q r hpq hqr
  dsimp [projSixVertexSTimesInvertibleMagmoid] at hpq hqr ⊢
  obtain ⟨pq, hpq'⟩ := Option.isSome_iff_exists.mp hpq
  obtain ⟨qr, hqr'⟩ := Option.isSome_iff_exists.mp hqr
  rw [hpq', hqr', Option.bind_some, Option.bind_some]
  cases hleft : projYbComposeSTimes? pq r with
  | some pqr => exact (projYbComposeSTimes?_assoc_left hpq' hqr' hleft).symm
  | none =>
    cases hright : projYbComposeSTimes? p qr with
    | none => rfl
    | some pqr =>
      exact absurd (projYbComposeSTimes?_assoc_right hpq' hqr' hright) (by simp [hleft])

private lemma projYbComposeNff?_assoc_left [NeZero (2 : K)]
    {p q r pq qr pqr : {p : PGL(4, K) // p ∈ ProjSixVertexNff K}}
    (hpq : projYbComposeNff? p q = some pq)
    (hqr : projYbComposeNff? q r = some qr)
    (hpqr : projYbComposeNff? pq r = some pqr) :
    projYbComposeNff? p qr = some pqr :=
  projYbComposeNff?_eq_some_iff.mpr <|
    isProjSixVertexSolution_assoc_left
      (projSixVertexNff_subset_projSixVertexSTimes p.2)
      (projSixVertexNff_subset_projSixVertexSTimes q.2)
      (projSixVertexNff_subset_projSixVertexSTimes r.2)
      (projSixVertexNff_subset_projSixVertexSTimes pq.2)
      (projSixVertexNff_subset_projSixVertexSTimes qr.2)
      (projSixVertexNff_subset_projSixVertexSTimes pqr.2)
      (projYbComposeNff?_eq_some_iff.mp hpq)
      (projYbComposeNff?_eq_some_iff.mp hqr)
      (projYbComposeNff?_eq_some_iff.mp hpqr)

private lemma projYbComposeNff?_assoc_right [NeZero (2 : K)]
    {p q r pq qr pqr : {p : PGL(4, K) // p ∈ ProjSixVertexNff K}}
    (hpq : projYbComposeNff? p q = some pq)
    (hqr : projYbComposeNff? q r = some qr)
    (hpqr : projYbComposeNff? p qr = some pqr) :
    projYbComposeNff? pq r = some pqr := by
  let M := projSixVertexNffInvertibleMagmoid (K := K)
  have h1 : M.mul? (M.inv r) (M.inv q) = some (M.inv qr) := M.mul?_inv_rev hqr
  have h2 : M.mul? (M.inv q) (M.inv p) = some (M.inv pq) := M.mul?_inv_rev hpq
  have h3 : M.mul? (M.inv qr) (M.inv p) = some (M.inv pqr) := M.mul?_inv_rev hpqr
  have h4 := projYbComposeNff?_assoc_left h1 h2 h3
  have h5 := M.mul?_inv_rev h4
  rw [M.inv_inv, M.inv_inv, M.inv_inv] at h5
  exact h5

/-- Two-way quasiassociativity of projective Yang-Baxter composition on
$\mathbb{P}(S_{\mathrm{nff}})$ when $\mathrm{char}(K) \neq 2$: whenever $p * q$ and $q * r$ are
defined in $\mathbb{P}(S_{\mathrm{nff}})$, $(p * q) * r$ is defined if and only if $p * (q * r)$
is defined, and the two partial products coincide. -/
theorem isQuasiassociative_projSixVertexNffInvertibleMagmoid [NeZero (2 : K)] :
    (projSixVertexNffInvertibleMagmoid (K := K)).toMagmoid.IsQuasiassociative := by
  rw [YangBaxter.Magmoid.isQuasiassociative_iff_bind_eq]
  intro p q r hpq hqr
  dsimp [projSixVertexNffInvertibleMagmoid] at hpq hqr ⊢
  obtain ⟨pq, hpq'⟩ := Option.isSome_iff_exists.mp hpq
  obtain ⟨qr, hqr'⟩ := Option.isSome_iff_exists.mp hqr
  rw [hpq', hqr', Option.bind_some, Option.bind_some]
  cases hleft : projYbComposeNff? pq r with
  | some pqr => exact (projYbComposeNff?_assoc_left hpq' hqr' hleft).symm
  | none =>
    cases hright : projYbComposeNff? p qr with
    | none => rfl
    | some pqr =>
      exact absurd (projYbComposeNff?_assoc_right hpq' hqr' hright) (by simp [hleft])

end WeightAssociativity

/-! ### 3. The Non-Free-Fermionic Yang-Baxter Groupoid $G_{\mathrm{nff}}$ -/

section NonFreeFermionicGroupoid

/-- Elements of the non-free-fermionic Yang-Baxter groupoid $G_{\mathrm{nff}}(K)$
(Section 4.2): projective non-free-fermionic matrices $[u] \in \mathbb{P}(S_{\mathrm{nff}})$
together with identity elements $(I, (\delta_1, \delta_2))$ for
$(\delta_1, \delta_2) \in (K^\times)^2$. -/
inductive NffGroupoidElem (K : Type*) [Field K] : Type _
  | nff : {p : PGL(4, K) // p ∈ ProjSixVertexNff K} → NffGroupoidElem K
  | id : Kˣ × Kˣ → NffGroupoidElem K

variable {K : Type*} [Field K]

theorem out_mem_sixVertexNff {p : PGL(4, K)} (hp : p ∈ ProjSixVertexNff K) :
    Quotient.out p ∈ SixVertexNff K := by
  rw [← mk_mem_projSixVertexNff_iff, mk_out_eq]
  exact hp

theorem projDelta1_eq_delta1_out {p : PGL(4, K)} (hp : p ∈ ProjSixVertexSTimes K) :
    projDelta1 ⟨p, hp⟩ = delta1 (Quotient.out p).1 := by
  have hmk : Matrix.ProjGenLinGroup.mk (Quotient.out p) = p := mk_out_eq p
  have hp' : Matrix.ProjGenLinGroup.mk (Quotient.out p) ∈ ProjSixVertexSTimes K := hmk.symm ▸ hp
  have hsub : (⟨Matrix.ProjGenLinGroup.mk (Quotient.out p), hp'⟩ :
      {q : PGL(4, K) // q ∈ ProjSixVertexSTimes K}) = ⟨p, hp⟩ := Subtype.ext hmk
  rw [← hsub, projDelta1_mk]

theorem projDelta2_eq_delta2_out {p : PGL(4, K)} (hp : p ∈ ProjSixVertexSTimes K) :
    projDelta2 ⟨p, hp⟩ = delta2 (Quotient.out p).1 := by
  have hmk : Matrix.ProjGenLinGroup.mk (Quotient.out p) = p := mk_out_eq p
  have hp' : Matrix.ProjGenLinGroup.mk (Quotient.out p) ∈ ProjSixVertexSTimes K := hmk.symm ▸ hp
  have hsub : (⟨Matrix.ProjGenLinGroup.mk (Quotient.out p), hp'⟩ :
      {q : PGL(4, K) // q ∈ ProjSixVertexSTimes K}) = ⟨p, hp⟩ := Subtype.ext hmk
  rw [← hsub, projDelta2_mk]

/-- Domain object $(\Delta_1(p), \Delta_2(p)) \in (K^\times)^2$ of a groupoid element. -/
def nffDom [NeZero (2 : K)] : NffGroupoidElem K → Kˣ × Kˣ
  | .nff p =>
      let hp := projSixVertexNff_subset_projSixVertexSTimes p.2
      let hout := out_mem_sixVertexNff p.2
      let hne := (isNonFreeFermionic_iff_deltas_ne_zero hout.1).mp hout.2
      (Units.mk0 (projDelta1 ⟨p.1, hp⟩) (projDelta1_eq_delta1_out hp ▸ hne.1),
       Units.mk0 (projDelta2 ⟨p.1, hp⟩) (projDelta2_eq_delta2_out hp ▸ hne.2))
  | .id δ => δ

/-- Codomain (range) object $(\Delta_1(p^{-1}), \Delta_2(p^{-1})) \in (K^\times)^2$ of a groupoid
element. -/
def nffRan [NeZero (2 : K)] : NffGroupoidElem K → Kˣ × Kˣ
  | .nff p => nffDom (.nff ⟨p.1⁻¹, inv_mem_projSixVertexNff p.2⟩)
  | .id δ => δ

/-- Unary inversion $g \mapsto g^{-1}$ on `NffGroupoidElem K`. -/
def nffInv : NffGroupoidElem K → NffGroupoidElem K
  | .nff p => .nff ⟨p.1⁻¹, inv_mem_projSixVertexNff p.2⟩
  | .id δ => .id δ

@[simp, grind =] theorem nffInv_inv (g : NffGroupoidElem K) : nffInv (nffInv g) = g := by
  cases g with
  | nff p => simp [nffInv]
  | id δ => rfl

@[simp, grind =] theorem nffRan_inv [NeZero (2 : K)] (g : NffGroupoidElem K) :
    nffRan (nffInv g) = nffDom g := by
  cases g <;> simp [nffRan, nffDom, nffInv]

@[simp, grind =] theorem nffDom_inv [NeZero (2 : K)] (g : NffGroupoidElem K) :
    nffDom (nffInv g) = nffRan g := by
  cases g <;> simp [nffRan, nffDom, nffInv]

/-- Partial binary Yang-Baxter multiplication on `NffGroupoidElem K` (Section 4.2, lines 543–546
and 611–618): $([u]) * ([v]) = (I, \Delta(u^{-1}))$ when $[v] = [u]^{-1}$,
$([u]) * ([v]) = [u * v]$ when $u * v \in \mathbb{P}(S_{\mathrm{nff}})$, and identity composition
at matching $\Delta$-objects. -/
noncomputable def nffMul? [NeZero (2 : K)] (g h : NffGroupoidElem K) :
    Option (NffGroupoidElem K) := by
  classical
  exact match g, h with
  | .nff p, .nff q =>
      if q.1 = p.1⁻¹ then some (.id (nffRan (.nff p)))
      else match projYbComposeNff? p q with
        | some r => some (.nff r)
        | none => none
  | .id δ, .nff q => if δ = nffRan (.nff q) then some (.nff q) else none
  | .nff p, .id δ => if nffDom (.nff p) = δ then some (.nff p) else none
  | .id δ₁, .id δ₂ => if δ₁ = δ₂ then some (.id δ₁) else none

/-- Left identity composition law in $G_{\mathrm{nff}}(K)$ (line 616). -/
theorem nffMul?_id_left_eq_some_iff [NeZero (2 : K)] (δ : Kˣ × Kˣ)
    (h k : NffGroupoidElem K) :
    nffMul? (.id δ) h = some k ↔ δ = nffRan h ∧ h = k := by
  classical
  cases h with
  | nff q => simp only [nffMul?]; split_ifs with hδ <;> simp [hδ, eq_comm]
  | id δ₂ => simp only [nffMul?, nffRan]; split_ifs with hδ <;> simp [hδ, eq_comm]

/-- Right identity composition law in $G_{\mathrm{nff}}(K)$ (line 617). -/
theorem nffMul?_id_right_eq_some_iff [NeZero (2 : K)] (g : NffGroupoidElem K)
    (δ : Kˣ × Kˣ) (k : NffGroupoidElem K) :
    nffMul? g (.id δ) = some k ↔ nffDom g = δ ∧ g = k := by
  classical
  cases g with
  | nff p => simp only [nffMul?]; split_ifs with hδ <;> simp [hδ, eq_comm]
  | id δ₁ => simp only [nffMul?, nffDom]; split_ifs with hδ <;> simp [hδ, eq_comm]

/-- Every element $g \in G_{\mathrm{nff}}(K)$ has left identity $(I, \mathrm{ran}(g))$
(line 616). -/
@[simp, grind =] theorem nffMul?_id_ran_left [NeZero (2 : K)] (g : NffGroupoidElem K) :
    nffMul? (.id (nffRan g)) g = some g :=
  (nffMul?_id_left_eq_some_iff (nffRan g) g g).mpr ⟨rfl, rfl⟩

/-- Every element $g \in G_{\mathrm{nff}}(K)$ has right identity $(I, \mathrm{dom}(g))$
(line 617). -/
@[simp, grind =] theorem nffMul?_id_dom_right [NeZero (2 : K)] (g : NffGroupoidElem K) :
    nffMul? g (.id (nffDom g)) = some g :=
  (nffMul?_id_right_eq_some_iff g (nffDom g) g).mpr ⟨rfl, rfl⟩

theorem nffMul?_nff_nff_inv [NeZero (2 : K)]
    (p : {p : PGL(4, K) // p ∈ ProjSixVertexNff K}) :
    nffMul? (.nff p) (.nff ⟨p.1⁻¹, inv_mem_projSixVertexNff p.2⟩) =
      some (.id (nffRan (.nff p))) := by
  classical
  simp [nffMul?]

theorem nffMul?_nff_nff_of_ne [NeZero (2 : K)]
    {p q : {p : PGL(4, K) // p ∈ ProjSixVertexNff K}} (hne : q.1 ≠ p.1⁻¹) :
    nffMul? (.nff p) (.nff q) = (projYbComposeNff? p q).map NffGroupoidElem.nff := by
  classical
  simp only [nffMul?, hne, ↓reduceIte]
  cases projYbComposeNff? p q <;> rfl

/-- Lifting map $\pi : G_{\mathrm{nff}}(K) \to \mathrm{Mat}_4(K)$ choosing a matrix representative
for each projective non-free-fermionic element and $I_4$ for each identity element (line 671). -/
noncomputable def nffLift : NffGroupoidElem K → Matrix (Fin 4) (Fin 4) K
  | .nff p => (Quotient.out p.1).1
  | .id _ => 1

private lemma isSolution_out_one_out_inv (p : PGL(4, K)) :
    IsSolution (matToEnd K (Quotient.out p).1) (matToEnd K 1)
      (matToEnd K (Quotient.out (p⁻¹ : PGL(4, K))).1) := by
  have h : IsProjSixVertexSolution p (1 : PGL(4, K)) p⁻¹ :=
    isProjSixVertexSolution_self_one_inv p
  unfold IsProjSixVertexSolution at h
  have h1 : Matrix.ProjGenLinGroup.mk (Quotient.out (1 : PGL(4, K))) =
      Matrix.ProjGenLinGroup.mk 1 := (mk_out_eq (1 : PGL(4, K))).trans (map_one _).symm
  obtain ⟨c, hc⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp h1
  have hc' : (1 : Matrix (Fin 4) (Fin 4) K) =
      c.1 • (Quotient.out (1 : PGL(4, K))).1 := by
    have := congrArg Units.val hc.symm
    rw [coe_mul_scalar] at this
    exact this
  rw [hc', _root_.map_smul, isSolution_units_smul_middle_iff]
  exact h

/-- Main Theorem (Section 1 & Theorem 4.6): for any composable pair $g, h \in G_{\mathrm{nff}}(K)$
with $g * h = k$, the lifted matrices satisfy the Yang-Baxter equation
$[[\pi(g), \pi(g * h), \pi(h)]] = 0$. -/
theorem isSolution_nffLift_mul? [NeZero (2 : K)] {g h k : NffGroupoidElem K}
    (hk : nffMul? g h = some k) :
    IsSolution (matToEnd K (nffLift g)) (matToEnd K (nffLift k)) (matToEnd K (nffLift h)) := by
  cases g with
  | nff p =>
    cases h with
    | nff q =>
      by_cases hinv : q.1 = p.1⁻¹
      · have hq : q = ⟨p.1⁻¹, inv_mem_projSixVertexNff p.2⟩ := Subtype.ext hinv
        subst hq
        rw [nffMul?_nff_nff_inv] at hk; cases hk
        exact isSolution_out_one_out_inv p.1
      · rw [nffMul?_nff_nff_of_ne hinv] at hk
        cases hcomp : projYbComposeNff? p q with
        | none => simp only [hcomp, Option.map_none, reduceCtorEq] at hk
        | some r =>
          simp only [hcomp, Option.map_some, Option.some.injEq] at hk
          subst hk
          exact projYbComposeNff?_eq_some_iff.mp hcomp
    | id δ =>
      obtain ⟨_, rfl⟩ := (nffMul?_id_right_eq_some_iff (.nff p) δ k).mp hk
      simp [nffLift, isSolution_one_right]
  | id δ =>
    cases h with
    | nff q =>
      obtain ⟨_, rfl⟩ := (nffMul?_id_left_eq_some_iff δ (.nff q) k).mp hk
      simp [nffLift, isSolution_one_left]
    | id δ₂ =>
      obtain ⟨_, rfl⟩ := (nffMul?_id_left_eq_some_iff δ (.id δ₂) k).mp hk
      simp [nffLift]

/-- Any `GL (Fin 4) K` representative `u` projecting to `p.1` differs from `nffLift (.nff p)`
by a unit scalar. -/
theorem exists_unit_smul_nffLift_of_mk_eq {p : {p : PGL(4, K) // p ∈ ProjSixVertexNff K}}
    {u : GL (Fin 4) K} (hu : Matrix.ProjGenLinGroup.mk u = p.1) :
    ∃ c : Kˣ, u.1 = c.1 • nffLift (.nff p) := by
  obtain ⟨c, hc⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp (hu.trans (mk_out_eq p.1).symm)
  refine ⟨c⁻¹, ?_⟩
  have hmat : c.1 • u.1 = (Quotient.out p.1).1 := by
    have := congrArg Units.val hc
    rw [coe_mul_scalar] at this
    exact this
  have hinv := congrArg (c⁻¹.1 • ·) hmat
  simpa [nffLift, smul_smul] using hinv

/-- Representative-independence for Theorem 4.6: whenever `nffMul? g h = some k`, any matrix
representatives differing from `nffLift g`, `nffLift h`, `nffLift k` by unit scalars satisfy
the Yang-Baxter equation `IsSolution (matToEnd K mg) (matToEnd K mk) (matToEnd K mh)`. -/
theorem isSolution_of_nffMul?_reps [NeZero (2 : K)] {g h k : NffGroupoidElem K}
    (hk : nffMul? g h = some k)
    {mg mh mk : Matrix (Fin 4) (Fin 4) K}
    (hmg : ∃ c : Kˣ, mg = c.1 • nffLift g)
    (hmh : ∃ c : Kˣ, mh = c.1 • nffLift h)
    (hmk : ∃ c : Kˣ, mk = c.1 • nffLift k) :
    IsSolution (matToEnd K mg) (matToEnd K mk) (matToEnd K mh) := by
  rcases hmg with ⟨cg, rfl⟩
  rcases hmh with ⟨ch, rfl⟩
  rcases hmk with ⟨ck, rfl⟩
  rw [_root_.map_smul, _root_.map_smul, _root_.map_smul,
    isSolution_units_smul_left_iff, isSolution_units_smul_middle_iff,
    isSolution_units_smul_right_iff]
  exact isSolution_nffLift_mul? hk

/-- Theorem 4.6 for an arbitrary section $\pi : G_{\mathrm{nff}}(K) \to \mathrm{Mat}_4(K)$ choosing
any $\mathrm{GL}_4(K)$ representative for each projective element and $I_4$ for each identity
element. -/
theorem isSolution_of_nffMul?_section [NeZero (2 : K)]
    (π : NffGroupoidElem K → Matrix (Fin 4) (Fin 4) K)
    (hπ_nff : ∀ p : {p : PGL(4, K) // p ∈ ProjSixVertexNff K},
      ∃ u : GL (Fin 4) K, Matrix.ProjGenLinGroup.mk u = p.1 ∧ π (.nff p) = u.1)
    (hπ_id : ∀ δ : Kˣ × Kˣ, π (.id δ) = 1)
    {g h k : NffGroupoidElem K} (hk : nffMul? g h = some k) :
    IsSolution (matToEnd K (π g)) (matToEnd K (π k)) (matToEnd K (π h)) := by
  have hrep : ∀ x : NffGroupoidElem K, ∃ c : Kˣ, π x = c.1 • nffLift x := by
    intro x
    cases x with
    | nff p =>
      obtain ⟨u, hu, hπu⟩ := hπ_nff p
      rw [hπu]
      exact exists_unit_smul_nffLift_of_mk_eq hu
    | id δ => exact ⟨1, by simp [nffLift, hπ_id δ]⟩
  exact isSolution_of_nffMul?_reps hk (hrep g) (hrep h) (hrep k)

/-- Left and right inverse composability on $G_{\mathrm{nff}}(K)$ (Section 4.2, item 2). -/
theorem nffMul?_inv_self [NeZero (2 : K)] (g : NffGroupoidElem K) :
    nffMul? (nffInv g) g = some (.id (nffDom g)) := by
  cases g with
  | nff p =>
    have h := nffMul?_nff_nff_inv (⟨p.1⁻¹, inv_mem_projSixVertexNff p.2⟩ :
      {q : PGL(4, K) // q ∈ ProjSixVertexNff K})
    simp only [inv_inv] at h
    rw [nffInv, ← nffRan_inv]
    exact h
  | id δ => rw [nffInv, nffMul?_id_left_eq_some_iff]; exact ⟨rfl, rfl⟩

theorem nffMul?_self_inv [NeZero (2 : K)] (g : NffGroupoidElem K) :
    nffMul? g (nffInv g) = some (.id (nffRan g)) := by
  cases g with
  | nff p => exact nffMul?_nff_nff_inv p
  | id δ => rw [nffInv, nffMul?_id_left_eq_some_iff]; exact ⟨rfl, rfl⟩

private lemma nffDom_eq_nffRan_of_projYbComposeNff? [NeZero (2 : K)]
    {p q r : {p : PGL(4, K) // p ∈ ProjSixVertexNff K}}
    (h : projYbComposeNff? p q = some r) :
    nffDom (.nff p) = nffRan (.nff q) := by
  have hsol := projYbComposeNff?_eq_some_iff.mp h
  rcases p with ⟨p, up, hup, rfl⟩
  rcases q with ⟨q, vq, hvq, rfl⟩
  rcases r with ⟨r, wr, hwr, rfl⟩
  rw [isProjSixVertexSolution_mk_iff] at hsol
  have hcomp := ((isSolution_sixVertexS_iff_compose hup.1.1 hwr.1.1 hvq.1.1).mp hsol).1
  have hdp := (isYBComposableWeights_iff_deltaPair_inv hup.1 hvq.1).mp hcomp
  ext <;> simp only [nffDom, nffRan, Units.val_mk0, ← map_inv, projDelta1_mk, projDelta2_mk]
  · exact congrArg Prod.fst hdp
  · exact congrArg Prod.snd hdp

private lemma projYbComposeNff?_inv_rev
    {p q r : {p : PGL(4, K) // p ∈ ProjSixVertexNff K}}
    (h : projYbComposeNff? p q = some r) :
    projYbComposeNff? ⟨q.1⁻¹, inv_mem_projSixVertexNff q.2⟩
      ⟨p.1⁻¹, inv_mem_projSixVertexNff p.2⟩ =
      some ⟨r.1⁻¹, inv_mem_projSixVertexNff r.2⟩ := by
  rw [projYbComposeNff?_eq_some_iff] at h ⊢
  exact (isProjSixVertexSolution_iff_inv_rev p.1 r.1 q.1).mp h

private lemma projYbComposeNff?_cancel_right
    {p q r : {p : PGL(4, K) // p ∈ ProjSixVertexNff K}}
    (h : projYbComposeNff? p q = some r) :
    projYbComposeNff? r ⟨q.1⁻¹, inv_mem_projSixVertexNff q.2⟩ = some p := by
  rw [projYbComposeNff?_eq_some_iff] at h ⊢
  exact (isProjSixVertexSolution_iff_right_inv p.1 r.1 q.1).mp h

private lemma projYbComposeNff?_cancel_left
    {p q r : {p : PGL(4, K) // p ∈ ProjSixVertexNff K}}
    (h : projYbComposeNff? p q = some r) :
    projYbComposeNff? ⟨p.1⁻¹, inv_mem_projSixVertexNff p.2⟩ r = some q := by
  rw [projYbComposeNff?_eq_some_iff] at h ⊢
  exact (isProjSixVertexSolution_iff_left_inv p.1 r.1 q.1).mp h

/-- Anti-multiplicativity $(g * h)^{-1} = h^{-1} * g^{-1}$ on `NffGroupoidElem K`. -/
theorem nffMul?_inv_rev [NeZero (2 : K)] {g h k : NffGroupoidElem K}
    (hk : nffMul? g h = some k) :
    nffMul? (nffInv h) (nffInv g) = some (nffInv k) := by
  cases g with
  | nff p =>
    cases h with
    | nff q =>
      by_cases hinv : q.1 = p.1⁻¹
      · have hq : q = ⟨p.1⁻¹, inv_mem_projSixVertexNff p.2⟩ := Subtype.ext hinv
        subst hq
        rw [nffMul?_nff_nff_inv] at hk; cases hk
        simpa [nffInv_inv, nffInv] using nffMul?_self_inv (.nff p)
      · rw [nffMul?_nff_nff_of_ne hinv] at hk
        cases hcomp : projYbComposeNff? p q with
        | none => simp only [hcomp, Option.map_none, reduceCtorEq] at hk
        | some r =>
          simp only [hcomp, Option.map_some, Option.some.injEq] at hk
          subst hk
          have hinv' : p.1⁻¹ ≠ (q.1⁻¹)⁻¹ := by
            rw [inv_inv]; intro heq; exact hinv heq.symm
          rw [nffInv, nffInv, nffMul?_nff_nff_of_ne hinv', projYbComposeNff?_inv_rev hcomp]
          rfl
    | id δ =>
      obtain ⟨hδ, rfl⟩ := (nffMul?_id_right_eq_some_iff (.nff p) δ k).mp hk
      rw [nffInv, nffInv, nffMul?_id_left_eq_some_iff]
      exact ⟨hδ.symm.trans (nffRan_inv (.nff p)).symm, rfl⟩
  | id δ =>
    cases h with
    | nff q =>
      obtain ⟨hδ, rfl⟩ := (nffMul?_id_left_eq_some_iff δ (.nff q) k).mp hk
      rw [nffInv, nffInv, nffMul?_id_right_eq_some_iff]
      exact ⟨hδ.symm, rfl⟩
    | id δ₂ =>
      obtain ⟨hδ, rfl⟩ := (nffMul?_id_left_eq_some_iff δ (.id δ₂) k).mp hk
      cases hδ
      rw [nffInv, nffInv, nffMul?_id_left_eq_some_iff]
      exact ⟨rfl, rfl⟩

private lemma projYbComposeNff?_ne_inv
    {p q r : {p : PGL(4, K) // p ∈ ProjSixVertexNff K}}
    (h : projYbComposeNff? p q = some r) : q.1 ≠ p.1⁻¹ := by
  intro heq
  have hq : q = ⟨p.1⁻¹, inv_mem_projSixVertexNff p.2⟩ := Subtype.ext heq
  subst hq
  have hsol := projYbComposeNff?_eq_some_iff.mp h
  have hr1 := projSixVertexS_unique_solution
    (p := ⟨p.1, projSixVertexSTimes_subset_projSixVertexS
      (projSixVertexNff_subset_projSixVertexSTimes p.2)⟩)
    (q := ⟨p.1⁻¹, projSixVertexSTimes_subset_projSixVertexS
      (projSixVertexNff_subset_projSixVertexSTimes (inv_mem_projSixVertexNff p.2))⟩)
    (r₁ := ⟨r.1, projSixVertexSTimes_subset_projSixVertexS
      (projSixVertexNff_subset_projSixVertexSTimes r.2)⟩)
    (r₂ := ⟨(1 : PGL(4, K)), one_mem_projSixVertexS⟩)
    hsol (isProjSixVertexSolution_self_one_inv p.1)
  exact one_notMem_projSixVertexNff ((congrArg Subtype.val hr1) ▸ r.2)

private lemma projYbComposeNff?_right_ne_self
    {p q r : {p : PGL(4, K) // p ∈ ProjSixVertexNff K}}
    (h : projYbComposeNff? p q = some r) : q.1⁻¹ ≠ r.1⁻¹ := by
  intro heq
  have hqr : q = r := Subtype.ext (inv_injective heq)
  subst hqr
  have hsol := projYbComposeNff?_eq_some_iff.mp h
  rw [isProjSixVertexSolution_iff_right_inv] at hsol
  have hp1 := projSixVertexS_unique_solution
    (p := ⟨q.1, projSixVertexSTimes_subset_projSixVertexS
      (projSixVertexNff_subset_projSixVertexSTimes q.2)⟩)
    (q := ⟨q.1⁻¹, projSixVertexSTimes_subset_projSixVertexS
      (projSixVertexNff_subset_projSixVertexSTimes (inv_mem_projSixVertexNff q.2))⟩)
    (r₁ := ⟨p.1, projSixVertexSTimes_subset_projSixVertexS
      (projSixVertexNff_subset_projSixVertexSTimes p.2)⟩)
    (r₂ := ⟨(1 : PGL(4, K)), one_mem_projSixVertexS⟩)
    hsol (isProjSixVertexSolution_self_one_inv q.1)
  exact one_notMem_projSixVertexNff ((congrArg Subtype.val hp1) ▸ p.2)

/-- Right and left inverse cancellation on `NffGroupoidElem K` (Section 4.2, item 3). -/
theorem nffMul?_cancel_right [NeZero (2 : K)] {g h k : NffGroupoidElem K}
    (hk : nffMul? g h = some k) :
    nffMul? k (nffInv h) = some g := by
  cases g with
  | nff p =>
    cases h with
    | nff q =>
      by_cases hinv : q.1 = p.1⁻¹
      · have hq : q = ⟨p.1⁻¹, inv_mem_projSixVertexNff p.2⟩ := Subtype.ext hinv
        subst hq
        rw [nffMul?_nff_nff_inv] at hk; cases hk
        have hpp : (⟨(p.1⁻¹)⁻¹, inv_mem_projSixVertexNff (inv_mem_projSixVertexNff p.2)⟩ :
            {x : PGL(4, K) // x ∈ ProjSixVertexNff K}) = p := Subtype.ext (inv_inv p.1)
        rw [nffInv, hpp, nffMul?_id_left_eq_some_iff]
        exact ⟨rfl, rfl⟩
      · rw [nffMul?_nff_nff_of_ne hinv] at hk
        cases hcomp : projYbComposeNff? p q with
        | none => simp only [hcomp, Option.map_none, reduceCtorEq] at hk
        | some r =>
          simp only [hcomp, Option.map_some, Option.some.injEq] at hk
          subst hk
          rw [nffInv, nffMul?_nff_nff_of_ne (projYbComposeNff?_right_ne_self hcomp),
            projYbComposeNff?_cancel_right hcomp]
          simp only [Option.map_some]
    | id δ =>
      obtain ⟨hδ, rfl⟩ := (nffMul?_id_right_eq_some_iff (.nff p) δ k).mp hk
      rw [nffInv, nffMul?_id_right_eq_some_iff]; exact ⟨hδ, rfl⟩
  | id δ =>
    cases h with
    | nff q =>
      obtain ⟨hδ, rfl⟩ := (nffMul?_id_left_eq_some_iff δ (.nff q) k).mp hk
      rw [hδ]; exact nffMul?_self_inv (.nff q)
    | id δ₂ =>
      obtain ⟨hδ, rfl⟩ := (nffMul?_id_left_eq_some_iff δ (.id δ₂) k).mp hk
      cases hδ
      rw [nffInv, nffMul?_id_left_eq_some_iff]; exact ⟨rfl, rfl⟩

theorem nffMul?_cancel_left [NeZero (2 : K)] {g h k : NffGroupoidElem K}
    (hk : nffMul? g h = some k) :
    nffMul? (nffInv g) k = some h := by
  have h1 := nffMul?_cancel_right (nffMul?_inv_rev hk)
  rw [nffInv_inv] at h1
  have h2 := nffMul?_inv_rev h1
  simpa [nffInv_inv] using h2

/-- `NffGroupoidElem K` equipped with `nffMul?` and `nffInv` forms an `InvertibleMagmoid`
(Section 4.2, items 1–3). -/
noncomputable def nffInvertibleMagmoid [NeZero (2 : K)] :
    InvertibleMagmoid (NffGroupoidElem K) where
  mul? := nffMul?
  inv := nffInv
  inv_inv := nffInv_inv
  mul?_inv_rev := nffMul?_inv_rev
  mul?_cancel_right := nffMul?_cancel_right
  mul?_cancel_left := nffMul?_cancel_left

private lemma nffDom_eq_of_nffMul? [NeZero (2 : K)] {g h k : NffGroupoidElem K}
    (hk : nffMul? g h = some k) : nffDom k = nffDom h := by
  cases g with
  | nff p =>
    cases h with
    | nff q =>
      by_cases hinv : q.1 = p.1⁻¹
      · have hq : q = ⟨p.1⁻¹, inv_mem_projSixVertexNff p.2⟩ := Subtype.ext hinv
        subst hq
        rw [nffMul?_nff_nff_inv] at hk; cases hk; rfl
      · rw [nffMul?_nff_nff_of_ne hinv] at hk
        cases hcomp : projYbComposeNff? p q with
        | none => simp only [hcomp, Option.map_none, reduceCtorEq] at hk
        | some r =>
          simp only [hcomp, Option.map_some, Option.some.injEq] at hk
          subst hk
          have hdom := nffDom_eq_nffRan_of_projYbComposeNff? (projYbComposeNff?_cancel_right hcomp)
          simpa [nffRan] using hdom
    | id δ =>
      obtain ⟨hδ, rfl⟩ := (nffMul?_id_right_eq_some_iff (.nff p) δ k).mp hk
      exact hδ
  | id δ =>
    cases h with
    | nff q =>
      obtain ⟨_, rfl⟩ := (nffMul?_id_left_eq_some_iff δ (.nff q) k).mp hk
      rfl
    | id δ₂ =>
      obtain ⟨_, rfl⟩ := (nffMul?_id_left_eq_some_iff δ (.id δ₂) k).mp hk
      rfl

private lemma nffRan_eq_of_nffMul? [NeZero (2 : K)] {g h k : NffGroupoidElem K}
    (hk : nffMul? g h = some k) : nffRan k = nffRan g := by
  have hrev := nffMul?_inv_rev hk
  have hdom := nffDom_eq_of_nffMul? hrev
  simpa [nffRan_inv] using hdom

private lemma projSixVertexS_unique_right {p w q₁ q₂ : PGL(4, K)}
    (hp : p ∈ ProjSixVertexS K) (hw : w ∈ ProjSixVertexS K)
    (hq₁ : q₁ ∈ ProjSixVertexS K) (hq₂ : q₂ ∈ ProjSixVertexS K)
    (h1 : IsProjSixVertexSolution p w q₁) (h2 : IsProjSixVertexSolution p w q₂) :
    q₁ = q₂ := by
  rcases hp with ⟨u, hu, rfl⟩
  rcases hw with ⟨v, hv, rfl⟩
  rcases hq₁ with ⟨w₁, hw₁, rfl⟩
  rcases hq₂ with ⟨w₂, hw₂, rfl⟩
  have h1' := (isProjSixVertexSolution_iff_left_inv _ _ _).mp
    ((isProjSixVertexSolution_iff_right_inv _ _ _).mp h1)
  have h2' := (isProjSixVertexSolution_iff_left_inv _ _ _).mp
    ((isProjSixVertexSolution_iff_right_inv _ _ _).mp h2)
  rw [← map_inv, ← map_inv, isProjSixVertexSolution_mk_iff] at h1' h2'
  obtain ⟨_, c₁, hc₁⟩ :=
    (isSolution_sixVertexS_iff_compose (inv_mem_sixVertexS hv) (inv_mem_sixVertexS hw₁) hu).mp h1'
  obtain ⟨_, c₂, hc₂⟩ :=
    (isSolution_sixVertexS_iff_compose (inv_mem_sixVertexS hv) (inv_mem_sixVertexS hw₂) hu).mp h2'
  have hinv_eq : Matrix.ProjGenLinGroup.mk w₁⁻¹ = Matrix.ProjGenLinGroup.mk w₂⁻¹ := by
    rw [Matrix.ProjGenLinGroup.mk_eq_mk_iff]
    refine ⟨c₁⁻¹ * c₂, ?_⟩
    apply Units.ext
    rw [coe_mul_scalar, hc₁, hc₂]
    simp [smul_smul, mul_right_comm]
  rw [map_inv, map_inv] at hinv_eq
  exact @inv_injective (PGL(4, K)) _ _ _ hinv_eq

private lemma nffMul?_assoc_nff_cancel [NeZero (2 : K)]
    {p q r pq qr : {p : PGL(4, K) // p ∈ ProjSixVertexNff K}}
    (hpq : q.1 ≠ p.1⁻¹) (hr : r.1 = pq.1⁻¹)
    (hcomp_pq : projYbComposeNff? p q = some pq)
    (hcomp_qr : projYbComposeNff? q r = some qr) :
    nffMul? (.nff p) (.nff qr) = some (.id (nffRan (.nff pq))) := by
  have hpq_sol : IsProjSixVertexSolution p.1 pq.1 q.1 :=
    projYbComposeNff?_eq_some_iff.mp hcomp_pq
  have hqr_sol : IsProjSixVertexSolution q.1 qr.1 pq.1⁻¹ :=
    hr ▸ projYbComposeNff?_eq_some_iff.mp hcomp_qr
  have h1'' : IsProjSixVertexSolution q.1⁻¹ pq.1⁻¹ p.1⁻¹ := by
    have ha := (isProjSixVertexSolution_iff_left_inv p.1 pq.1 q.1).mp hpq_sol
    have hb := (isProjSixVertexSolution_iff_inv_rev p.1⁻¹ q.1 pq.1).mp ha
    have hc := (isProjSixVertexSolution_iff_right_inv pq.1⁻¹ q.1⁻¹ (p.1⁻¹)⁻¹).mp hb
    rw [@inv_inv (PGL(4, K)) _ p.1] at hc
    exact hc
  have h2'' : IsProjSixVertexSolution q.1⁻¹ pq.1⁻¹ qr.1 := by
    have ha := (isProjSixVertexSolution_iff_right_inv q.1 qr.1 pq.1⁻¹).mp hqr_sol
    have hb := (isProjSixVertexSolution_iff_inv_rev qr.1 q.1 (pq.1⁻¹)⁻¹).mp ha
    have hc := (isProjSixVertexSolution_iff_right_inv ((pq.1⁻¹)⁻¹)⁻¹ q.1⁻¹ qr.1⁻¹).mp hb
    rw [@inv_inv (PGL(4, K)) _ pq.1, @inv_inv (PGL(4, K)) _ qr.1] at hc
    exact hc
  have hqr_val : qr.1 = p.1⁻¹ := projSixVertexS_unique_right
    (projSixVertexSTimes_subset_projSixVertexS
      (projSixVertexNff_subset_projSixVertexSTimes (inv_mem_projSixVertexNff q.2)))
    (projSixVertexSTimes_subset_projSixVertexS
      (projSixVertexNff_subset_projSixVertexSTimes (inv_mem_projSixVertexNff pq.2)))
    (projSixVertexSTimes_subset_projSixVertexS
      (projSixVertexNff_subset_projSixVertexSTimes qr.2))
    (projSixVertexSTimes_subset_projSixVertexS
      (projSixVertexNff_subset_projSixVertexSTimes (inv_mem_projSixVertexNff p.2)))
    h2'' h1''
  have hpq_mul : nffMul? (.nff p) (.nff q) = some (.nff pq) := by
    rw [nffMul?_nff_nff_of_ne hpq, hcomp_pq]
    simp only [Option.map_some]
  have hdom : nffRan (.nff pq) = nffRan (.nff p) := nffRan_eq_of_nffMul? hpq_mul
  have hqr_sub : qr = ⟨p.1⁻¹, inv_mem_projSixVertexNff p.2⟩ := Subtype.ext hqr_val
  rw [hqr_sub, nffMul?_nff_nff_inv]
  exact congrArg (fun δ ↦ some (NffGroupoidElem.id δ)) hdom.symm

private lemma nffMul?_assoc_nff_generic [NeZero (2 : K)]
    {p q r : {p : PGL(4, K) // p ∈ ProjSixVertexNff K}}
    {gh ghl hl : NffGroupoidElem K}
    (hpq : q.1 ≠ p.1⁻¹) (hqr : r.1 ≠ q.1⁻¹)
    (hgh : nffMul? (.nff p) (.nff q) = some gh)
    (hghl : nffMul? gh (.nff r) = some ghl)
    (hhl : nffMul? (.nff q) (.nff r) = some hl) :
    nffMul? (.nff p) hl = some ghl := by
  rw [nffMul?_nff_nff_of_ne hpq] at hgh
  rw [nffMul?_nff_nff_of_ne hqr] at hhl
  cases hcomp_pq : projYbComposeNff? p q with
  | none => simp only [hcomp_pq, Option.map_none, reduceCtorEq] at hgh
  | some pq =>
    cases hcomp_qr : projYbComposeNff? q r with
    | none => simp only [hcomp_qr, Option.map_none, reduceCtorEq] at hhl
    | some qr =>
      simp only [hcomp_pq, Option.map_some, Option.some.injEq] at hgh
      simp only [hcomp_qr, Option.map_some, Option.some.injEq] at hhl
      subst gh; subst hl
      by_cases hpqr_inv : r.1 = pq.1⁻¹
      · have hr : r = ⟨pq.1⁻¹, inv_mem_projSixVertexNff pq.2⟩ := Subtype.ext hpqr_inv
        rw [hr, nffMul?_nff_nff_inv] at hghl; cases hghl
        exact nffMul?_assoc_nff_cancel hpq hpqr_inv hcomp_pq hcomp_qr
      · rw [nffMul?_nff_nff_of_ne hpqr_inv] at hghl
        cases hcomp_pqr : projYbComposeNff? pq r with
        | none => simp only [hcomp_pqr, Option.map_none, reduceCtorEq] at hghl
        | some pqr =>
          simp only [hcomp_pqr, Option.map_some, Option.some.injEq] at hghl
          subst ghl
          have hassoc := projYbComposeNff?_assoc_left hcomp_pq hcomp_qr hcomp_pqr
          rw [nffMul?_nff_nff_of_ne (projYbComposeNff?_ne_inv hassoc), hassoc]
          simp only [Option.map_some]

private lemma nffMul?_assoc_nff_nff_nff [NeZero (2 : K)]
    {p q r : {p : PGL(4, K) // p ∈ ProjSixVertexNff K}}
    {gh ghl hl : NffGroupoidElem K}
    (hgh : nffMul? (.nff p) (.nff q) = some gh)
    (hghl : nffMul? gh (.nff r) = some ghl)
    (hhl : nffMul? (.nff q) (.nff r) = some hl) :
    nffMul? (.nff p) hl = some ghl := by
  by_cases hpq : q.1 = p.1⁻¹
  · have hq : q = ⟨p.1⁻¹, inv_mem_projSixVertexNff p.2⟩ := Subtype.ext hpq
    subst hq
    rw [nffMul?_nff_nff_inv] at hgh; cases hgh
    obtain ⟨_, rfl⟩ := (nffMul?_id_left_eq_some_iff (nffRan (.nff p)) (.nff r) ghl).mp hghl
    have h1 := nffMul?_cancel_left hhl
    simpa [nffInv, inv_inv] using h1
  · by_cases hqr : r.1 = q.1⁻¹
    · have hr : r = ⟨q.1⁻¹, inv_mem_projSixVertexNff q.2⟩ := Subtype.ext hqr
      subst hr
      rw [nffMul?_nff_nff_inv] at hhl; cases hhl
      have h1 : nffMul? gh (.nff ⟨q.1⁻¹, inv_mem_projSixVertexNff q.2⟩) = some (.nff p) :=
        nffMul?_cancel_right hgh
      cases Option.some.inj (h1.symm.trans hghl)
      rw [nffMul?_nff_nff_of_ne hpq] at hgh
      cases hcomp : projYbComposeNff? p q with
      | none => simp [hcomp] at hgh
      | some pq =>
        rw [nffMul?_id_right_eq_some_iff]
        exact ⟨nffDom_eq_nffRan_of_projYbComposeNff? hcomp, rfl⟩
    · exact nffMul?_assoc_nff_generic hpq hqr hgh hghl hhl

/-- Lemma 4.4 / Corollary 4.5 (left-to-right associativity on defined triples): whenever
$(g * h) * l$ and $h * l$ are both defined in $G_{\mathrm{nff}}(K)$, $g * (h * l)$ is defined and
equals $(g * h) * l$. -/
theorem nffMul?_assoc_of_defined [NeZero (2 : K)]
    {g h l gh ghl hl : NffGroupoidElem K}
    (hgh : nffMul? g h = some gh) (hghl : nffMul? gh l = some ghl)
    (hhl : nffMul? h l = some hl) :
    nffMul? g hl = some ghl := by
  cases g with
  | id δ =>
    obtain ⟨hδ, rfl⟩ := (nffMul?_id_left_eq_some_iff δ h gh).mp hgh
    have hdom : δ = nffRan hl := hδ.trans (nffRan_eq_of_nffMul? hhl).symm
    rw [nffMul?_id_left_eq_some_iff]
    exact ⟨hdom, Option.some.inj (hhl.symm.trans hghl)⟩
  | nff p =>
    cases h with
    | id δ =>
      obtain ⟨_, rfl⟩ := (nffMul?_id_right_eq_some_iff (.nff p) δ gh).mp hgh
      obtain ⟨_, rfl⟩ := (nffMul?_id_left_eq_some_iff δ l hl).mp hhl
      exact hghl
    | nff q =>
      cases l with
      | id δ =>
        obtain ⟨hδ, rfl⟩ := (nffMul?_id_right_eq_some_iff (.nff q) δ hl).mp hhl
        have hdom : nffDom gh = δ := (nffDom_eq_of_nffMul? hgh).trans hδ
        obtain ⟨_, rfl⟩ := (nffMul?_id_right_eq_some_iff gh δ ghl).mp hghl
        exact hgh
      | nff r =>
        exact nffMul?_assoc_nff_nff_nff hgh hghl hhl

/-- Lemma 4.4 / Corollary 4.5 (right-to-left associativity on defined triples): whenever
$g * (h * l)$ and $g * h$ are both defined in $G_{\mathrm{nff}}(K)$, $(g * h) * l$ is defined and
equals $g * (h * l)$. -/
theorem nffMul?_assoc_of_defined_right [NeZero (2 : K)]
    {g h l gh ghl hl : NffGroupoidElem K}
    (hgh : nffMul? g h = some gh) (hhl : nffMul? h l = some hl)
    (hghl : nffMul? g hl = some ghl) :
    nffMul? gh l = some ghl := by
  have hres := nffMul?_assoc_of_defined
    (nffMul?_inv_rev hhl) (nffMul?_inv_rev hghl) (nffMul?_inv_rev hgh)
  simpa [nffInv_inv] using nffMul?_inv_rev hres

/-- Lemma 4.4 / Corollary 4.5 (quasiassociativity of $G_{\mathrm{nff}}(K)$): whenever $g * h$
and $h * l$ are defined in $G_{\mathrm{nff}}(K)$, $(g * h) * l$ is defined if and only if
$g * (h * l)$ is defined, and the two partial products coincide. -/
theorem isQuasiassociative_nffInvertibleMagmoid [NeZero (2 : K)] :
    (nffInvertibleMagmoid (K := K)).toMagmoid.IsQuasiassociative := by
  rw [YangBaxter.Magmoid.isQuasiassociative_iff_bind_eq]
  intro g h l hgh hhl
  dsimp [nffInvertibleMagmoid] at hgh hhl ⊢
  obtain ⟨gh, hgh'⟩ := Option.isSome_iff_exists.mp hgh
  obtain ⟨hl, hhl'⟩ := Option.isSome_iff_exists.mp hhl
  rw [hgh', hhl', Option.bind_some, Option.bind_some]
  cases hleft : nffMul? gh l with
  | some ghl => exact (nffMul?_assoc_of_defined hgh' hleft hhl').symm
  | none =>
    cases hright : nffMul? g hl with
    | none => rfl
    | some ghl => exact absurd (nffMul?_assoc_of_defined_right hgh' hhl' hright) (by simp [hleft])

end NonFreeFermionicGroupoid

end Papers.arxiv_2210_14883.SixVertex
