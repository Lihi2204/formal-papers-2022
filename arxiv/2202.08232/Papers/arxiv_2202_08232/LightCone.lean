module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erfan Abedi, Salman Beigi, Leila Taghavi,
   "Quantum Lazy Training", arXiv:2202.08232, https://arxiv.org/abs/2202.08232, DOI:
   https://doi.org/10.22331/q-2023-04-27-989. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_08232.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Geometrically Local Parameterized Quantum Circuits and Light-Cone Theory

This module formalizes Section 3 (`sec:QNN`) of Abedi, Beigi, and Taghavi, *Quantum Lazy Training*
(`arXiv:2202.08232`), including `ParamGate`, `LocalLayer`, `circuitUnitary`, the multi-layer
backward light-cone theorem `circuitUnitary_conj_lightCone`, `GeometricallyLocalPQC`, graph-degree
cardinality bounds on `lightCone`/`revLightCone`/`activeTriples`/`affectedTriples`, and the first
and second partial derivative bounds for local observables.
-/

public section

namespace Papers.arxiv_2202_08232

open Matrix Finset
open scoped InnerProductSpace RealInnerProductSpace

/-! ### Geometrically local parameterized quantum circuits (`sec:QNN`) -/

section QuantumCircuit

/-- The computational-basis zero state `|0⋯0⟩ ∈ (ℂ²)^{⊗ m}`. -/
noncomputable def zeroKet (m : ℕ) : Cslib.Quantum.Qubits m :=
  Cslib.Quantum.ket (fun _ : Fin m => false)

theorem zeroKet_ofLp (m : ℕ) (b : Fin m → Bool) :
    (zeroKet m).ofLp b = if b = fun _ => false then 1 else 0 := by
  simp [zeroKet]

theorem norm_zeroKet (m : ℕ) : ‖zeroKet m‖ = 1 :=
  Cslib.Quantum.norm_ket _

/-- Quantum expectation value `Re ⟨0⋯0| U† O U |0⋯0⟩` (`eq:Q-model-Func`). For Hermitian `O`, the
complex quadratic form `⟨0⋯0| U† O U |0⋯0⟩` is purely real. -/
noncomputable def obsExpectation {m : ℕ} (U : Matrix.unitaryGroup (Fin m → Bool) ℂ)
    (O : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) : ℝ :=
  (⟪Matrix.toEuclideanCLM (𝕜 := ℂ) U.1 (zeroKet m),
    Matrix.toEuclideanCLM (𝕜 := ℂ) O
      (Matrix.toEuclideanCLM (𝕜 := ℂ) U.1 (zeroKet m))⟫_ℂ).re

/-- Inner-product expression for `obsExpectation`. -/
theorem obsExpectation_eq_inner {m : ℕ} (U : Matrix.unitaryGroup (Fin m → Bool) ℂ)
    (O : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) :
    obsExpectation U O =
      (⟪Matrix.toEuclideanCLM (𝕜 := ℂ) U.1 (zeroKet m),
        Matrix.toEuclideanCLM (𝕜 := ℂ) O
          (Matrix.toEuclideanCLM (𝕜 := ℂ) U.1 (zeroKet m))⟫_ℂ).re := by
  rfl

/-- Equivalent conjugated-operator expression `Re ⟨0⋯0| (U† O U) |0⋯0⟩`. -/
theorem obsExpectation_eq_conj {m : ℕ} (U : Matrix.unitaryGroup (Fin m → Bool) ℂ)
    (O : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) :
    obsExpectation U O =
      (⟪zeroKet m, Matrix.toEuclideanCLM (𝕜 := ℂ)
        (U.1ᴴ * O * U.1) (zeroKet m)⟫_ℂ).re := by
  unfold obsExpectation
  congr 1
  have h1 : Matrix.toEuclideanCLM (𝕜 := ℂ) (U.1ᴴ * O * U.1) =
      (Matrix.toEuclideanCLM (𝕜 := ℂ) U.1).adjoint.comp
        ((Matrix.toEuclideanCLM (𝕜 := ℂ) O).comp
          (Matrix.toEuclideanCLM (𝕜 := ℂ) U.1)) := by
    rw [map_mul, map_mul, ← Matrix.star_eq_conjTranspose, map_star]
    rfl
  rw [h1, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right]

/-- For a Hermitian observable `O`, `obsExpectation U O` equals the full complex matrix element
`⟨0⋯0| U† O U |0⋯0⟩ = (U† O U)_{0, 0}`. -/
theorem ofReal_obsExpectation_eq_entry {m : ℕ} (U : Matrix.unitaryGroup (Fin m → Bool) ℂ)
    {O : Matrix (Fin m → Bool) (Fin m → Bool) ℂ} (hO : O.IsHermitian) :
    (obsExpectation U O : ℂ) =
      (U.1ᴴ * O * U.1) (fun _ => false) (fun _ => false) := by
  have hHerm : (U.1ᴴ * O * U.1).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hO.eq, Matrix.mul_assoc]
  have hinner :
      ⟪zeroKet m, Matrix.toEuclideanCLM (𝕜 := ℂ)
        (U.1ᴴ * O * U.1) (zeroKet m)⟫_ℂ =
        (U.1ᴴ * O * U.1) (fun _ => false) (fun _ => false) := by
    rw [PiLp.inner_apply]
    simp only [zeroKet, Matrix.ofLp_toEuclideanCLM, Cslib.Quantum.ket_apply,
      Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single (fun _ : Fin m => false)]
    · simp only [↓reduceIte, RCLike.inner_apply, map_one, mul_one]
      rw [Finset.sum_eq_single (fun _ : Fin m => false)]
      · simp
      · intro b _ hb
        simp [hb]
      · intro h
        exact absurd (Finset.mem_univ _) h
    · intro b _ hb
      simp [hb]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [obsExpectation_eq_conj, hinner]
  have hself : star ((U.1ᴴ * O * U.1) (fun _ => false) (fun _ => false)) =
      (U.1ᴴ * O * U.1) (fun _ => false) (fun _ => false) := by
    have := congrFun (congrFun hHerm.eq (fun _ => false)) (fun _ => false)
    simpa only [Matrix.conjTranspose_apply] using this
  exact Complex.conj_eq_iff_re.mp hself

/-- A local gate in a parameterized quantum circuit on `m` qubits and `p` real parameters,
supported on qubits `support` and depending only on parameter indices `paramSupport`. -/
structure ParamGate (m p : ℕ) (X : Type*) where
  /-- The subset of qubits on which the gate acts nontrivially. -/
  support : Finset (Fin m)
  /-- The subset of parameter indices on which the gate depends. -/
  paramSupport : Finset (Fin p)
  /-- The unitary matrix of the gate as a function of parameters `Θ` and input `x`. -/
  unitary : EuclideanSpace ℝ (Fin p) → X → Matrix.unitaryGroup (Fin m → Bool) ℂ
  /-- The gate acts only on qubits in `support`. -/
  supported : ∀ Θ x, SupportedOn support (unitary Θ x).1
  /-- The gate depends only on parameters in `paramSupport`. -/
  param_indep : ∀ Θ Θ' x,
    (∀ j ∈ paramSupport, Θ.ofLp j = Θ'.ofLp j) → unitary Θ x = unitary Θ' x

/-- A commuting layer of graph-local gates on a simple graph `G` over `m` qubits. Every gate acts
on a single qubit or on two adjacent qubits of `G`, and all gates in the layer pairwise commute. -/
structure LocalLayer (m p : ℕ) (X : Type*) (G : SimpleGraph (Fin m)) where
  /-- The list of gates in this layer. -/
  gates : List (ParamGate m p X)
  /-- Every gate acts within a clique of diameter at most `1` in `G`. -/
  graph_local : ∀ g ∈ gates, ∀ u ∈ g.support, ∀ v ∈ g.support, u = v ∨ G.Adj u v
  /-- Gates within the layer pairwise commute. -/
  commute : ∀ g₁ ∈ gates, ∀ g₂ ∈ gates, ∀ Θ x,
    g₁.unitary Θ x * g₂.unitary Θ x = g₂.unitary Θ x * g₁.unitary Θ x

/-- The unitary operator of a single layer `lay`. -/
noncomputable def LocalLayer.unitary {m p : ℕ} {X : Type*} {G : SimpleGraph (Fin m)}
    (lay : LocalLayer m p X G) (Θ : EuclideanSpace ℝ (Fin p)) (x : X) :
    Matrix.unitaryGroup (Fin m → Bool) ℂ :=
  (lay.gates.map fun g => g.unitary Θ x).prod

theorem LocalLayer.unitary_eq_prod {m p : ℕ} {X : Type*} {G : SimpleGraph (Fin m)}
    (lay : LocalLayer m p X G) (Θ : EuclideanSpace ℝ (Fin p)) (x : X) :
    lay.unitary Θ x = (lay.gates.map fun g => g.unitary Θ x).prod := by
  rfl

/-- The total unitary `U_L ⋯ U_1` of a list of layers applied first to last. -/
noncomputable def circuitUnitary {m p : ℕ} {X : Type*} {G : SimpleGraph (Fin m)} :
    List (LocalLayer m p X G) → EuclideanSpace ℝ (Fin p) → X →
      Matrix.unitaryGroup (Fin m → Bool) ℂ
  | [], _, _ => 1
  | lay :: rest, Θ, x => circuitUnitary rest Θ x * lay.unitary Θ x

@[simp]
theorem circuitUnitary_nil {m p : ℕ} {X : Type*} {G : SimpleGraph (Fin m)}
    (Θ : EuclideanSpace ℝ (Fin p)) (x : X) :
    circuitUnitary ([] : List (LocalLayer m p X G)) Θ x = 1 := by rfl

@[simp]
theorem circuitUnitary_cons {m p : ℕ} {X : Type*} {G : SimpleGraph (Fin m)}
    (lay : LocalLayer m p X G) (rest : List (LocalLayer m p X G))
    (Θ : EuclideanSpace ℝ (Fin p)) (x : X) :
    circuitUnitary (lay :: rest) Θ x = circuitUnitary rest Θ x * lay.unitary Θ x := by rfl

/-- Partitioning a commuting list of monoid elements by a predicate preserves the product. -/
private theorem list_prod_eq_filter_mul_filter_not {M : Type*} [Monoid M] {α : Type*}
    (p : α → Bool) :
    ∀ (l : List α) (f : α → M),
      (∀ a ∈ l, ∀ b ∈ l, f a * f b = f b * f a) →
      (l.map f).prod = ((l.filter (fun a => !p a)).map f).prod * ((l.filter p).map f).prod
  | [], _, _ => by simp
  | a :: l, f, hcomm => by
    have hcomm_l : ∀ x ∈ l, ∀ y ∈ l, f x * f y = f y * f x :=
      fun x hx y hy => hcomm x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy)
    have hcomm_a : ∀ b ∈ l, f a * f b = f b * f a :=
      fun b hb => hcomm a List.mem_cons_self b (List.mem_cons_of_mem a hb)
    have ih := list_prod_eq_filter_mul_filter_not p l f hcomm_l
    have hcomm_prod : ∀ (s : List α), (∀ b ∈ s, f a * f b = f b * f a) →
        f a * (s.map f).prod = (s.map f).prod * f a := by
      intro s hs
      induction s with
      | nil => simp
      | cons b s' ihs =>
        simp only [List.map_cons, List.prod_cons, ← mul_assoc]
        rw [hs b List.mem_cons_self, mul_assoc,
          ihs (fun c hc => hs c (List.mem_cons_of_mem b hc)), mul_assoc]
    cases hp : p a
    · simp only [List.map_cons, List.prod_cons, List.filter_cons, hp, Bool.not_false,
        ↓reduceIte, Bool.false_eq_true, ih, mul_assoc]
    · simp only [List.map_cons, List.prod_cons, List.filter_cons, hp, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, ih]
      rw [← mul_assoc, hcomm_prod (l.filter (fun x => !p x))
        (fun b hb => hcomm_a b (List.mem_of_mem_filter hb)), mul_assoc]

/-- Conjugating an operator supported on `S` by a unitary product of gates disjoint from `S` leaves
the operator invariant. -/
private theorem conj_eq_self_of_disjoint_list {m : ℕ} {S : Finset (Fin m)}
    {A : Matrix (Fin m → Bool) (Fin m → Bool) ℂ} (hA : SupportedOn S A) :
    ∀ (l : List (Matrix.unitaryGroup (Fin m → Bool) ℂ)),
      (∀ U ∈ l, ∃ T : Finset (Fin m), Disjoint T S ∧ SupportedOn T U.1) →
      l.prod.1ᴴ * A * l.prod.1 = A
  | [], _ => by simp
  | U :: l, hl => by
    obtain ⟨T, hTS, hU⟩ := hl U List.mem_cons_self
    have hrest := conj_eq_self_of_disjoint_list hA l
      (fun V hV => hl V (List.mem_cons_of_mem U hV))
    have hUcomm : U.1 * A = A * U.1 :=
      hU.commute_of_disjoint hTS hA
    have hUunit : U.1ᴴ * U.1 = 1 := by
      simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.2
    have hUconj : U.1ᴴ * A * U.1 = A := by
      rw [Matrix.mul_assoc U.1ᴴ A U.1, ← hUcomm, ← Matrix.mul_assoc, hUunit,
        Matrix.one_mul]
    simp only [List.prod_cons, Submonoid.coe_mul, Matrix.conjTranspose_mul]
    calc
      l.prod.1ᴴ * U.1ᴴ * A * (U.1 * l.prod.1)
        = l.prod.1ᴴ * (U.1ᴴ * A * U.1) * l.prod.1 := by
          simp only [Matrix.mul_assoc]
      _ = l.prod.1ᴴ * A * l.prod.1 := by rw [hUconj]
      _ = A := hrest

/-- Single-layer light-cone reduction: conjugating an operator `A` supported on `S` by a commuting
graph-local layer `lay` depends only on the gates in `lay` whose support intersects `S`, yields an
operator supported on `stepNhd G S`, and depends only on parameters of those intersecting gates. -/
theorem LocalLayer.conj_eq_hit {m p : ℕ} {X : Type*} {G : SimpleGraph (Fin m)}
    [DecidableRel G.Adj] (lay : LocalLayer m p X G) {S : Finset (Fin m)}
    {A : Matrix (Fin m → Bool) (Fin m → Bool) ℂ} (hA : SupportedOn S A)
    (Θ : EuclideanSpace ℝ (Fin p)) (x : X) :
    let hit : List (ParamGate m p X) := lay.gates.filter (fun g => decide (¬Disjoint g.support S))
    let H : Matrix.unitaryGroup (Fin m → Bool) ℂ := (hit.map fun g => g.unitary Θ x).prod
    ((lay.unitary Θ x).1ᴴ * A * (lay.unitary Θ x).1 = H.1ᴴ * A * H.1) ∧
      SupportedOn (stepNhd G S) ((lay.unitary Θ x).1ᴴ * A * (lay.unitary Θ x).1) := by
  intro hit H
  let pred : ParamGate m p X → Bool := fun g => decide (¬Disjoint g.support S)
  let miss : List (ParamGate m p X) := lay.gates.filter (fun g => !pred g)
  let M : Matrix.unitaryGroup (Fin m → Bool) ℂ := (miss.map fun g => g.unitary Θ x).prod
  have hsplit : lay.unitary Θ x = M * H :=
    list_prod_eq_filter_mul_filter_not pred lay.gates (fun g => g.unitary Θ x)
      (fun g₁ hg₁ g₂ hg₂ => lay.commute g₁ hg₁ g₂ hg₂ Θ x)
  have hMconj : M.1ᴴ * A * M.1 = A := by
    apply conj_eq_self_of_disjoint_list hA
    intro U hU
    rw [List.mem_map] at hU
    obtain ⟨g, hg, rfl⟩ := hU
    have hg_miss := (List.mem_filter.mp hg).2
    have hdisj : Disjoint g.support S := by
      simpa only [pred, Bool.not_eq_true', decide_eq_false_iff_not, not_not] using hg_miss
    exact ⟨g.support, hdisj, g.supported Θ x⟩
  have hconj :
      (lay.unitary Θ x).1ᴴ * A * (lay.unitary Θ x).1 = H.1ᴴ * A * H.1 := by
    rw [hsplit, Submonoid.coe_mul, Matrix.conjTranspose_mul]
    calc
      H.1ᴴ * M.1ᴴ * A * (M.1 * H.1)
        = H.1ᴴ * (M.1ᴴ * A * M.1) * H.1 := by
          simp only [Matrix.mul_assoc]
      _ = H.1ᴴ * A * H.1 := by rw [hMconj]
  have hHsupp : SupportedOn (stepNhd G S) H.1 := by
    have hprod_supp : ∀ (l : List (ParamGate m p X)),
        (∀ g ∈ l, g.support ⊆ stepNhd G S) →
        SupportedOn (stepNhd G S) ((l.map fun (g : ParamGate m p X) => g.unitary Θ x).prod).1 := by
      intro l hl
      induction l with
      | nil => exact supportedOn_one _
      | cons g l' ih =>
        simp only [List.map_cons, List.prod_cons, Submonoid.coe_mul]
        exact ((g.supported Θ x).mono (hl g List.mem_cons_self)).mul
          (ih fun g' hg' => hl g' (List.mem_cons_of_mem g hg'))
    apply hprod_supp hit
    intro g hg
    obtain ⟨hg_mem, hg_hit⟩ := List.mem_filter.mp hg
    have hndisj : ¬Disjoint g.support S := of_decide_eq_true hg_hit
    rw [Finset.not_disjoint_iff] at hndisj
    obtain ⟨u, hu_g, hu_S⟩ := hndisj
    intro v hv_g
    rw [mem_stepNhd]
    rcases lay.graph_local g hg_mem u hu_g v hv_g with rfl | hadj
    · exact Or.inl hu_S
    · exact Or.inr ⟨u, hu_S, hadj⟩
  refine ⟨hconj, ?_⟩
  rw [hconj]
  exact (hHsupp.conjTranspose.mul (hA.mono (subset_stepNhd G S))).mul hHsupp

/-- Multi-layer light-cone support and parameter-locality theorem: conjugating an operator `O`
supported on `S` by `layers` yields an operator supported on `iterNhd G layers.length S` whose value
depends only on parameters with `paramSite j ∈ iterNhd G layers.length S`. -/
theorem circuitUnitary_conj_lightCone {m p : ℕ} {X : Type*} {G : SimpleGraph (Fin m)}
    [DecidableRel G.Adj] (paramSite : Fin p → Fin m)
    (layers : List (LocalLayer m p X G))
    (hsite : ∀ lay ∈ layers, ∀ g ∈ lay.gates, ∀ j ∈ g.paramSupport, paramSite j ∈ g.support)
    {S : Finset (Fin m)} {O : Matrix (Fin m → Bool) (Fin m → Bool) ℂ}
    (hO : SupportedOn S O) (x : X) :
    (∀ Θ, SupportedOn (iterNhd G layers.length S)
      ((circuitUnitary layers Θ x).1ᴴ * O * (circuitUnitary layers Θ x).1)) ∧
    (∀ Θ Θ',
      (∀ j : Fin p, paramSite j ∈ iterNhd G layers.length S → Θ.ofLp j = Θ'.ofLp j) →
      (circuitUnitary layers Θ x).1ᴴ * O * (circuitUnitary layers Θ x).1 =
        (circuitUnitary layers Θ' x).1ᴴ * O * (circuitUnitary layers Θ' x).1) := by
  induction layers with
  | nil =>
    refine ⟨fun _ => by simpa [iterNhd_zero] using hO, fun _ _ _ => by simp⟩
  | cons lay rest ih =>
    have hsite_rest : ∀ l ∈ rest, ∀ g ∈ l.gates, ∀ j ∈ g.paramSupport, paramSite j ∈ g.support :=
      fun l hl => hsite l (List.mem_cons_of_mem lay hl)
    obtain ⟨hsupp_rest, hindep_rest⟩ := ih hsite_rest
    let S' := iterNhd G rest.length S
    have hlen : iterNhd G (lay :: rest).length S = stepNhd G S' := by
      simp only [List.length_cons, iterNhd_succ, S']
    have hstep (Θ : EuclideanSpace ℝ (Fin p)) :=
      lay.conj_eq_hit (hsupp_rest Θ) Θ x
    refine ⟨fun Θ => ?_, fun Θ Θ' heq => ?_⟩
    · rw [hlen, circuitUnitary_cons, Submonoid.coe_mul, Matrix.conjTranspose_mul]
      have hassoc :
          (lay.unitary Θ x).1ᴴ * (circuitUnitary rest Θ x).1ᴴ * O *
              ((circuitUnitary rest Θ x).1 * (lay.unitary Θ x).1) =
            (lay.unitary Θ x).1ᴴ *
              ((circuitUnitary rest Θ x).1ᴴ * O * (circuitUnitary rest Θ x).1) *
              (lay.unitary Θ x).1 := by
        simp only [Matrix.mul_assoc]
      rw [hassoc]
      exact (hstep Θ).2
    · rw [hlen] at heq
      have hAeq :
          (circuitUnitary rest Θ x).1ᴴ * O * (circuitUnitary rest Θ x).1 =
            (circuitUnitary rest Θ' x).1ᴴ * O * (circuitUnitary rest Θ' x).1 :=
        hindep_rest Θ Θ' fun j hj => heq j (subset_stepNhd G S' hj)
      have hH_eq :
          ((lay.gates.filter fun g => decide (¬Disjoint g.support S')).map
              fun g => g.unitary Θ x).prod =
            ((lay.gates.filter fun g => decide (¬Disjoint g.support S')).map
              fun g => g.unitary Θ' x).prod := by
        congr 1
        refine List.map_congr_left fun g hg => ?_
        obtain ⟨hg_mem, hg_hit⟩ := List.mem_filter.mp hg
        have hndisj : ¬Disjoint g.support S' := of_decide_eq_true hg_hit
        rw [Finset.not_disjoint_iff] at hndisj
        obtain ⟨u, hu_g, hu_S'⟩ := hndisj
        apply g.param_indep Θ Θ' x
        intro j hj
        apply heq j
        have hv_g : paramSite j ∈ g.support := hsite lay List.mem_cons_self g hg_mem j hj
        rw [mem_stepNhd]
        rcases lay.graph_local g hg_mem u hu_g (paramSite j) hv_g with hEq | hadj
        · exact Or.inl (hEq ▸ hu_S')
        · exact Or.inr ⟨u, hu_S', hadj⟩
      have hassoc (θ : EuclideanSpace ℝ (Fin p)) :
          (circuitUnitary (lay :: rest) θ x).1ᴴ * O * (circuitUnitary (lay :: rest) θ x).1 =
            (lay.unitary θ x).1ᴴ *
              ((circuitUnitary rest θ x).1ᴴ * O * (circuitUnitary rest θ x).1) *
              (lay.unitary θ x).1 := by
        simp only [circuitUnitary_cons, Submonoid.coe_mul, Matrix.conjTranspose_mul,
          Matrix.mul_assoc]
      rw [hassoc Θ, hassoc Θ', (hstep Θ).1, (hstep Θ').1, hAeq, hH_eq]

/-- A geometrically local parameterized quantum circuit on `m` qubits arranged on a bounded-degree
graph `G` with `p` real parameters, derivative bound `c > 0` (`eq:bound-derivative-gate`), and
geometrically local Hermitian observables `obs k` (`eq:observable-local`) with `‖obs k‖ ≤ 1`. -/
structure GeometricallyLocalPQC (m p : ℕ) (X : Type*) (G : SimpleGraph (Fin m))
    [DecidableRel G.Adj] where
  /-- Upper bound on the vertex degree of `G`. -/
  maxDeg : ℕ
  /-- Every vertex of `G` has degree at most `maxDeg`. -/
  degree_le : ∀ v : Fin m, G.degree v ≤ maxDeg
  /-- The sequence of commuting graph-local layers, applied first to last. -/
  layers : List (LocalLayer m p X G)
  /-- The qubit vertex hosting each parameter `θ_j`. -/
  paramSite : Fin p → Fin m
  /-- Every parameter used by a gate is hosted on a qubit in that gate's support. -/
  paramSite_mem : ∀ lay ∈ layers, ∀ g ∈ lay.gates, ∀ j ∈ g.paramSupport, paramSite j ∈ g.support
  /-- Upper bound on the number of parameters hosted at any single qubit. -/
  maxParamsPerSite : ℕ
  /-- Each qubit hosts at most `maxParamsPerSite` parameters. -/
  params_per_site_le : ∀ v : Fin m,
    (Finset.univ.filter fun j => paramSite j = v).card ≤ maxParamsPerSite
  /-- Locality radius of the local observables `O_k` around qubit `k`. -/
  obsRadius : ℕ
  /-- The local observables `O_1, …, O_m` (`eq:observable-local`). -/
  obs : Fin m → Matrix (Fin m → Bool) (Fin m → Bool) ℂ
  /-- Each local observable is Hermitian. -/
  obs_hermitian : ∀ k : Fin m, (obs k).IsHermitian
  /-- Each `O_k` acts only on qubits within `obsRadius` graph steps of qubit `k`. -/
  obs_supported : ∀ k : Fin m, SupportedOn (iterNhd G obsRadius {k}) (obs k)
  /-- Operator-norm bound `‖O_k‖ ≤ 1` (`eq:observable-local`). -/
  obs_norm_le : ∀ k : Fin m, ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (obs k)‖ ≤ 1
  /-- Derivative bound constant `c > 0` (`eq:bound-derivative-gate`). -/
  derivBound : ℝ
  /-- Positivity of `c > 0`. -/
  derivBound_pos : 0 < derivBound
  /-- The circuit unitary is twice continuously differentiable in `Θ` for every input `x`. -/
  contDiff_unitary : ∀ x : X,
    ContDiff ℝ 2 (fun Θ : EuclideanSpace ℝ (Fin p) =>
      Matrix.toEuclideanCLM (𝕜 := ℂ) (circuitUnitary layers Θ x).1)
  /-- First-derivative bound `‖∂_j U(Θ, x)‖ ≤ c` (`eq:bound-derivative-gate`). -/
  norm_partialDeriv_unitary_le : ∀ (j : Fin p) (Θ : EuclideanSpace ℝ (Fin p)) (x : X),
    ‖partialDeriv j (fun θ =>
      Matrix.toEuclideanCLM (𝕜 := ℂ) (circuitUnitary layers θ x).1) Θ‖ ≤ derivBound
  /-- Second-derivative bound `‖∂_i ∂_j U(Θ, x)‖ ≤ c` (`eq:bound-derivative-gate`). -/
  norm_partialDeriv₂_unitary_le : ∀ (i j : Fin p) (Θ : EuclideanSpace ℝ (Fin p)) (x : X),
    ‖partialDeriv₂ i j (fun θ =>
      Matrix.toEuclideanCLM (𝕜 := ℂ) (circuitUnitary layers θ x).1) Θ‖ ≤ derivBound

namespace GeometricallyLocalPQC

variable {m p : ℕ} {X : Type*} {G : SimpleGraph (Fin m)} [DecidableRel G.Adj]
variable (C : GeometricallyLocalPQC m p X G)

/-- Total normalized local observable `O = (1 / √m) ∑_{k=1}^m O_k` (`eq:observable-local`). -/
noncomputable def totalObs : Matrix (Fin m → Bool) (Fin m → Bool) ℂ :=
  ((1 / Real.sqrt m : ℝ) : ℂ) • ∑ k : Fin m, C.obs k

/-- Local observable expectation `f_k(Θ, x) = ⟨0⋯0| U†(Θ, x) O_k U(Θ, x) |0⋯0⟩` (`eq:fkx`). -/
noncomputable def localModelFn (k : Fin m) (Θ : EuclideanSpace ℝ (Fin p)) (x : X) : ℝ :=
  obsExpectation (circuitUnitary C.layers Θ x) (C.obs k)

theorem localModelFn_eq (k : Fin m) (Θ : EuclideanSpace ℝ (Fin p)) (x : X) :
    C.localModelFn k Θ x = obsExpectation (circuitUnitary C.layers Θ x) (C.obs k) := by
  rfl

/-- Full quantum model function `f(Θ, x) = ⟨0⋯0| U†(Θ, x) O U(Θ, x) |0⋯0⟩`
(`eq:Q-model-Func`). -/
noncomputable def modelFn (Θ : EuclideanSpace ℝ (Fin p)) (x : X) : ℝ :=
  obsExpectation (circuitUnitary C.layers Θ x) C.totalObs

/-- Linearity decomposition `f(Θ, x) = (1 / √m) ∑_{k=1}^m f_k(Θ, x)` (`eq:observable-local-MF`).
-/
theorem modelFn_eq_sum_localModelFn (Θ : EuclideanSpace ℝ (Fin p)) (x : X) :
    C.modelFn Θ x = (1 / Real.sqrt m) * ∑ k : Fin m, C.localModelFn k Θ x := by
  unfold modelFn localModelFn obsExpectation totalObs
  rw [map_smul, map_sum, FunLike.coe_smul, Pi.smul_apply,
    FunLike.coe_sum, Finset.sum_apply,
    inner_smul_right, inner_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, Complex.re_sum]

/-- Effective light-cone graph radius `obsRadius + layers.length`. -/
def coneRadius : ℕ :=
  C.obsRadius + C.layers.length

/-- Geometric backward light cone `𝒩_k ⊆ Fin p` of observable `O_k`. -/
def lightCone (k : Fin m) : Finset (Fin p) :=
  Finset.univ.filter fun j => C.paramSite j ∈ iterNhd G C.coneRadius {k}

/-- Reverse light cone: the set of observable indices `k` whose light cone contains `j`. -/
def revLightCone (j : Fin p) : Finset (Fin m) :=
  Finset.univ.filter fun k => j ∈ C.lightCone k

/-- Set of active triples `Γ = {(k, k', j) : j ∈ 𝒩_k ∩ 𝒩_{k'}}` (`eq:def-set-Gamma`). -/
def activeTriples : Finset (Fin m × Fin m × Fin p) :=
  Finset.univ.filter fun t => t.2.2 ∈ C.lightCone t.1 ∧ t.2.2 ∈ C.lightCone t.2.1

/-- Set of triples in `Γ` whose value can depend on parameter `θ_{j₀}`, namely those with
`j₀ ∈ 𝒩_k ∪ 𝒩_{k'}`. -/
def affectedTriples (j₀ : Fin p) : Finset (Fin m × Fin m × Fin p) :=
  C.activeTriples.filter fun t => j₀ ∈ C.lightCone t.1 ∨ j₀ ∈ C.lightCone t.2.1

theorem mem_lightCone {k : Fin m} {j : Fin p} :
    j ∈ C.lightCone k ↔ C.paramSite j ∈ iterNhd G C.coneRadius {k} := by
  simp [lightCone]

theorem mem_revLightCone {j : Fin p} {k : Fin m} :
    k ∈ C.revLightCone j ↔ j ∈ C.lightCone k := by
  simp [revLightCone]

theorem mem_activeTriples {t : Fin m × Fin m × Fin p} :
    t ∈ C.activeTriples ↔ t.2.2 ∈ C.lightCone t.1 ∧ t.2.2 ∈ C.lightCone t.2.1 := by
  simp [activeTriples]

theorem mem_affectedTriples {j₀ : Fin p} {t : Fin m × Fin m × Fin p} :
    t ∈ C.affectedTriples j₀ ↔
      t ∈ C.activeTriples ∧ (j₀ ∈ C.lightCone t.1 ∨ j₀ ∈ C.lightCone t.2.1) := by
  simp [affectedTriples]

theorem affectedTriples_subset_activeTriples (j₀ : Fin p) :
    C.affectedTriples j₀ ⊆ C.activeTriples :=
  Finset.filter_subset _ _

/-- The local observable expectation `f_k(Θ, x)` depends only on parameters in `𝒩_k`. -/
theorem localModelFn_eq_of_eq_on_lightCone (k : Fin m) {Θ Θ' : EuclideanSpace ℝ (Fin p)} (x : X)
    (heq : ∀ j ∈ C.lightCone k, Θ.ofLp j = Θ'.ofLp j) :
    C.localModelFn k Θ x = C.localModelFn k Θ' x := by
  unfold localModelFn
  rw [obsExpectation_eq_conj, obsExpectation_eq_conj]
  have h := (circuitUnitary_conj_lightCone C.paramSite C.layers C.paramSite_mem
    (C.obs_supported k) x).2 Θ Θ'
  rw [← iterNhd_add] at h
  rw [h fun j hj => heq j (C.mem_lightCone.mpr hj)]

/-- For `j ∉ 𝒩_k`, the partial derivative `∂_j f_k(Θ, x)` vanishes identically. -/
theorem partialDeriv_localModelFn_eq_zero_of_notMem_lightCone {k : Fin m} {j : Fin p}
    (hj : j ∉ C.lightCone k) (Θ : EuclideanSpace ℝ (Fin p)) (x : X) :
    partialDeriv j (fun θ => C.localModelFn k θ x) Θ = 0 := by
  apply partialDeriv_eq_zero_of_const_coord
  intro s
  apply C.localModelFn_eq_of_eq_on_lightCone k x
  intro l hl
  have hlj : l ≠ j := fun h => hj (h ▸ hl)
  exact updateCoord_ofLp_ne Θ hlj s

/-- For `i ∉ 𝒩_k`, the mixed second partial derivative `∂_i ∂_j f_k(Θ, x)` vanishes identically. -/
theorem partialDeriv₂_localModelFn_eq_zero_of_notMem_lightCone {k : Fin m} {i j : Fin p}
    (hi : i ∉ C.lightCone k) (Θ : EuclideanSpace ℝ (Fin p)) (x : X) :
    partialDeriv₂ i j (fun θ => C.localModelFn k θ x) Θ = 0 := by
  rw [partialDeriv₂_eq]
  by_cases hij : j = i
  · subst hij
    apply partialDeriv_eq_zero_of_const_coord
    intro s
    rw [C.partialDeriv_localModelFn_eq_zero_of_notMem_lightCone hi,
      C.partialDeriv_localModelFn_eq_zero_of_notMem_lightCone hi]
  · apply partialDeriv_eq_zero_of_const_coord
    intro s
    apply partialDeriv_congr_updateCoord (updateCoord_ofLp_ne Θ hij s)
    intro t
    apply C.localModelFn_eq_of_eq_on_lightCone k x
    intro l hl
    have hli : l ≠ i := fun h => hi (h ▸ hl)
    by_cases hlj : l = j
    · subst hlj
      simp [updateCoord_ofLp_same]
    · simp [updateCoord_ofLp_ne, hlj, hli]

/-- Cardinality bound on each backward light cone:
`|𝒩_k| ≤ maxParamsPerSite * (maxDeg + 1) ^ coneRadius`. -/
theorem card_lightCone_le (k : Fin m) :
    (C.lightCone k).card ≤ C.maxParamsPerSite * (C.maxDeg + 1) ^ C.coneRadius := by
  have hsub : C.lightCone k ⊆ (iterNhd G C.coneRadius {k}).biUnion
      (fun v => Finset.univ.filter fun j : Fin p => C.paramSite j = v) := by
    intro j hj
    rw [Finset.mem_biUnion]
    exact ⟨C.paramSite j, C.mem_lightCone.mp hj, by simp⟩
  calc
    (C.lightCone k).card
      ≤ ((iterNhd G C.coneRadius {k}).biUnion
          (fun v => Finset.univ.filter fun j : Fin p => C.paramSite j = v)).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ v ∈ iterNhd G C.coneRadius {k},
          (Finset.univ.filter fun j : Fin p => C.paramSite j = v).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ iterNhd G C.coneRadius {k}, C.maxParamsPerSite := by
        gcongr with v _
        exact C.params_per_site_le v
    _ = (iterNhd G C.coneRadius {k}).card * C.maxParamsPerSite := by
        simp [Finset.sum_const]
    _ ≤ (C.maxDeg + 1) ^ C.coneRadius * C.maxParamsPerSite :=
        Nat.mul_le_mul_right _ (card_iterNhd_singleton_le G C.degree_le C.coneRadius k)
    _ = C.maxParamsPerSite * (C.maxDeg + 1) ^ C.coneRadius := Nat.mul_comm _ _

/-- Cardinality bound on each reverse light cone:
`|{k : j ∈ 𝒩_k}| ≤ (maxDeg + 1) ^ coneRadius`. -/
theorem card_revLightCone_le (j : Fin p) :
    (C.revLightCone j).card ≤ (C.maxDeg + 1) ^ C.coneRadius := by
  have heq : C.revLightCone j = iterNhd G C.coneRadius {C.paramSite j} := by
    ext k
    rw [mem_revLightCone, mem_lightCone, mem_iterNhd_singleton_comm]
  rw [heq]
  exact card_iterNhd_singleton_le G C.degree_le C.coneRadius (C.paramSite j)

/-- Cardinality bound on the set of active triples `Γ`:
`|Γ| ≤ m * maxParamsPerSite * (maxDeg + 1) ^ (2 * coneRadius)`. -/
theorem card_activeTriples_le :
    C.activeTriples.card ≤ m * C.maxParamsPerSite * (C.maxDeg + 1) ^ (2 * C.coneRadius) := by
  have hsub : C.activeTriples ⊆
      Finset.univ.biUnion fun k : Fin m =>
        (C.lightCone k).biUnion fun j : Fin p =>
          (C.revLightCone j).image fun k' => (k, k', j) := by
    intro ⟨k, k', j⟩ ht
    rw [mem_activeTriples] at ht
    rw [Finset.mem_biUnion]
    refine ⟨k, Finset.mem_univ k, ?_⟩
    rw [Finset.mem_biUnion]
    refine ⟨j, ht.1, ?_⟩
    rw [Finset.mem_image]
    exact ⟨k', C.mem_revLightCone.mpr ht.2, rfl⟩
  calc
    C.activeTriples.card
      ≤ (Finset.univ.biUnion fun k : Fin m =>
          (C.lightCone k).biUnion fun j : Fin p =>
            (C.revLightCone j).image fun k' => (k, k', j)).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ k : Fin m, ((C.lightCone k).biUnion fun j : Fin p =>
          (C.revLightCone j).image fun k' => (k, k', j)).card := Finset.card_biUnion_le
    _ ≤ ∑ k : Fin m, ∑ j ∈ C.lightCone k, ((C.revLightCone j).image fun k' => (k, k', j)).card := by
        gcongr with k _
        exact Finset.card_biUnion_le
    _ ≤ ∑ k : Fin m, ∑ j ∈ C.lightCone k, (C.revLightCone j).card := by
        gcongr with k _ j _
        exact Finset.card_image_le
    _ ≤ ∑ k : Fin m, ∑ _j ∈ C.lightCone k, (C.maxDeg + 1) ^ C.coneRadius := by
        gcongr with k _ j _
        exact C.card_revLightCone_le j
    _ = ∑ k : Fin m, (C.lightCone k).card * (C.maxDeg + 1) ^ C.coneRadius := by
        simp [Finset.sum_const]
    _ ≤ ∑ _k : Fin m,
          (C.maxParamsPerSite * (C.maxDeg + 1) ^ C.coneRadius) * (C.maxDeg + 1) ^ C.coneRadius := by
        gcongr with k _
        exact C.card_lightCone_le k
    _ = m * C.maxParamsPerSite * (C.maxDeg + 1) ^ (2 * C.coneRadius) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        rw [two_mul, pow_add]
        ring

/-- Cardinality bound on the triples in `Γ` affected by changing parameter `θ_{j₀}`:
`#{(k, k', ℓ) ∈ Γ : j₀ ∈ 𝒩_k ∪ 𝒩_{k'}} ≤ 2 * maxParamsPerSite * (maxDeg + 1) ^ (3 * coneRadius)`.
-/
theorem card_affectedTriples_le (j₀ : Fin p) :
    (C.affectedTriples j₀).card ≤
      2 * C.maxParamsPerSite * (C.maxDeg + 1) ^ (3 * C.coneRadius) := by
  let A : Finset (Fin m × Fin m × Fin p) :=
    (C.revLightCone j₀).biUnion fun k =>
      (C.lightCone k).biUnion fun j =>
        (C.revLightCone j).image fun k' => (k, k', j)
  let B : Finset (Fin m × Fin m × Fin p) :=
    (C.revLightCone j₀).biUnion fun k' =>
      (C.lightCone k').biUnion fun j =>
        (C.revLightCone j).image fun k => (k, k', j)
  have hsub : C.affectedTriples j₀ ⊆ A ∪ B := by
    intro ⟨k, k', j⟩ ht
    simp only [affectedTriples, Finset.mem_filter, mem_activeTriples] at ht
    rcases ht.2 with hk | hk'
    · refine Finset.mem_union_left B ?_
      simp only [A, Finset.mem_biUnion, Finset.mem_image, mem_revLightCone]
      exact ⟨k, hk, j, ht.1.1, k', ht.1.2, rfl⟩
    · refine Finset.mem_union_right A ?_
      simp only [B, Finset.mem_biUnion, Finset.mem_image, mem_revLightCone]
      exact ⟨k', hk', j, ht.1.2, k, ht.1.1, rfl⟩
  have hbound (f : Fin m → Fin m → Fin p → Fin m × Fin m × Fin p) :
      ((C.revLightCone j₀).biUnion fun k =>
        (C.lightCone k).biUnion fun j =>
          (C.revLightCone j).image fun k' => f k k' j).card ≤
        C.maxParamsPerSite * (C.maxDeg + 1) ^ (3 * C.coneRadius) := by
    calc
      ((C.revLightCone j₀).biUnion fun k =>
          (C.lightCone k).biUnion fun j =>
            (C.revLightCone j).image fun k' => f k k' j).card
        ≤ ∑ k ∈ C.revLightCone j₀,
            ((C.lightCone k).biUnion fun j =>
              (C.revLightCone j).image fun k' => f k k' j).card := Finset.card_biUnion_le
      _ ≤ ∑ k ∈ C.revLightCone j₀, ∑ j ∈ C.lightCone k,
            ((C.revLightCone j).image fun k' => f k k' j).card := by
          gcongr with k _
          exact Finset.card_biUnion_le
      _ ≤ ∑ k ∈ C.revLightCone j₀, ∑ j ∈ C.lightCone k, (C.revLightCone j).card := by
          gcongr with k _ j _
          exact Finset.card_image_le
      _ ≤ ∑ k ∈ C.revLightCone j₀, ∑ _j ∈ C.lightCone k, (C.maxDeg + 1) ^ C.coneRadius := by
          gcongr with k _ j _
          exact C.card_revLightCone_le j
      _ = ∑ k ∈ C.revLightCone j₀, (C.lightCone k).card * (C.maxDeg + 1) ^ C.coneRadius := by
          simp [Finset.sum_const]
      _ ≤ ∑ _k ∈ C.revLightCone j₀,
            (C.maxParamsPerSite * (C.maxDeg + 1) ^ C.coneRadius) *
              (C.maxDeg + 1) ^ C.coneRadius := by
          gcongr with k _
          exact C.card_lightCone_le k
      _ = (C.revLightCone j₀).card *
            ((C.maxParamsPerSite * (C.maxDeg + 1) ^ C.coneRadius) *
              (C.maxDeg + 1) ^ C.coneRadius) := by
          simp [Finset.sum_const]
      _ ≤ (C.maxDeg + 1) ^ C.coneRadius *
            ((C.maxParamsPerSite * (C.maxDeg + 1) ^ C.coneRadius) *
              (C.maxDeg + 1) ^ C.coneRadius) :=
          Nat.mul_le_mul_right _ (C.card_revLightCone_le j₀)
      _ = C.maxParamsPerSite * (C.maxDeg + 1) ^ (3 * C.coneRadius) := by
          have h3 : 3 * C.coneRadius = C.coneRadius + C.coneRadius + C.coneRadius := by ring
          rw [h3, pow_add, pow_add]
          ring
  calc
    (C.affectedTriples j₀).card ≤ (A ∪ B).card := Finset.card_le_card hsub
    _ ≤ A.card + B.card := Finset.card_union_le A B
    _ ≤ C.maxParamsPerSite * (C.maxDeg + 1) ^ (3 * C.coneRadius) +
          C.maxParamsPerSite * (C.maxDeg + 1) ^ (3 * C.coneRadius) :=
        Nat.add_le_add (hbound fun k k' j => (k, k', j)) (hbound fun k' k j => (k, k', j))
    _ = 2 * C.maxParamsPerSite * (C.maxDeg + 1) ^ (3 * C.coneRadius) := by ring

/-! ### Smoothness and derivative bounds for `localModelFn` and `modelFn` -/

/-- A unitary matrix acts as a linear isometry on `Cslib.Quantum.Qubits m`, so `‖U |0⋯0⟩‖ = 1`. -/
theorem norm_toEuclideanCLM_unitary_zeroKet (U : Matrix.unitaryGroup (Fin m → Bool) ℂ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) U.1 (zeroKet m)‖ = 1 := by
  have h : Matrix.toEuclideanCLM (𝕜 := ℂ) U.1 (zeroKet m) =
      Unitary.linearIsometryEquiv
        ⟨Matrix.toEuclideanCLM (𝕜 := ℂ) U.1, Unitary.map_mem _ U.2⟩ (zeroKet m) :=
    rfl
  rw [h, LinearIsometryEquiv.norm_map, norm_zeroKet]

/-- Value bound `|f_k(Θ, x)| ≤ 1`. -/
theorem abs_localModelFn_le_one (k : Fin m) (Θ : EuclideanSpace ℝ (Fin p)) (x : X) :
    |C.localModelFn k Θ x| ≤ 1 := by
  unfold localModelFn obsExpectation
  let ψ := Matrix.toEuclideanCLM (𝕜 := ℂ) (circuitUnitary C.layers Θ x).1 (zeroKet m)
  let O := Matrix.toEuclideanCLM (𝕜 := ℂ) (C.obs k)
  have hψ : ‖ψ‖ = 1 := norm_toEuclideanCLM_unitary_zeroKet _
  calc
    |(⟪ψ, O ψ⟫_ℂ).re| ≤ ‖⟪ψ, O ψ⟫_ℂ‖ := Complex.abs_re_le_norm _
    _ ≤ ‖ψ‖ * ‖O ψ‖ := norm_inner_le_norm _ _
    _ ≤ ‖ψ‖ * (‖O‖ * ‖ψ‖) := by gcongr; exact O.le_opNorm ψ
    _ ≤ 1 * (1 * 1) := by rw [hψ]; gcongr; exact C.obs_norm_le k
    _ = 1 := by norm_num

/-- Every local model function `Θ ↦ f_k(Θ, x)` is `C^2`. -/
theorem contDiff_localModelFn (k : Fin m) (x : X) :
    ContDiff ℝ 2 (fun Θ => C.localModelFn k Θ x) := by
  unfold localModelFn obsExpectation
  let ev : (Cslib.Quantum.Qubits m →L[ℂ] Cslib.Quantum.Qubits m) →L[ℝ] Cslib.Quantum.Qubits m :=
    (ContinuousLinearMap.apply ℂ (Cslib.Quantum.Qubits m) (zeroKet m)).restrictScalars ℝ
  have hU : ContDiff ℝ 2 (fun Θ =>
      Matrix.toEuclideanCLM (𝕜 := ℂ) (circuitUnitary C.layers Θ x).1 (zeroKet m)) :=
    ev.contDiff.comp (C.contDiff_unitary x)
  have hOU : ContDiff ℝ 2 (fun Θ =>
      Matrix.toEuclideanCLM (𝕜 := ℂ) (C.obs k)
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (circuitUnitary C.layers Θ x).1
          (zeroKet m))) :=
    (Matrix.toEuclideanCLM (𝕜 := ℂ) (C.obs k)).restrictScalars ℝ |>.contDiff.comp hU
  exact Complex.reCLM.contDiff.comp (hU.inner ℂ hOU)

/-- The full model function `Θ ↦ f(Θ, x)` is `C^2`. -/
theorem contDiff_modelFn (x : X) : ContDiff ℝ 2 (fun Θ => C.modelFn Θ x) := by
  have heq : (fun Θ => C.modelFn Θ x) =
      fun Θ => (1 / Real.sqrt m) * ∑ k : Fin m, C.localModelFn k Θ x :=
    funext fun Θ => C.modelFn_eq_sum_localModelFn Θ x
  rw [heq]
  exact contDiff_const.mul (ContDiff.sum fun k _ => C.contDiff_localModelFn k x)

/-- First partial derivative formula for `localModelFn`. -/
private theorem partialDeriv_localModelFn_eq (k : Fin m) (j : Fin p)
    (Θ : EuclideanSpace ℝ (Fin p)) (x : X) :
    let Uop := fun θ =>
      Matrix.toEuclideanCLM (𝕜 := ℂ) (circuitUnitary C.layers θ x).1
    let Oop := Matrix.toEuclideanCLM (𝕜 := ℂ) (C.obs k)
    partialDeriv j (fun θ => C.localModelFn k θ x) Θ =
      (⟪Uop Θ (zeroKet m), Oop (partialDeriv j Uop Θ (zeroKet m))⟫_ℂ +
        ⟪partialDeriv j Uop Θ (zeroKet m), Oop (Uop Θ (zeroKet m))⟫_ℂ).re := by
  intro Uop Oop
  let ev : (Cslib.Quantum.Qubits m →L[ℂ] Cslib.Quantum.Qubits m) →L[ℝ] Cslib.Quantum.Qubits m :=
    (ContinuousLinearMap.apply ℂ (Cslib.Quantum.Qubits m) (zeroKet m)).restrictScalars ℝ
  have hUdiff : Differentiable ℝ Uop := (C.contDiff_unitary x).differentiable (by decide)
  have hUd : HasDerivAt (fun s => Uop (updateCoord Θ j s)) (partialDeriv j Uop Θ) (Θ.ofLp j) :=
    hasDerivAt_updateCoord_partialDeriv (hUdiff Θ) j
  have hψ : HasDerivAt (fun s => Uop (updateCoord Θ j s) (zeroKet m))
      (partialDeriv j Uop Θ (zeroKet m)) (Θ.ofLp j) :=
    ev.hasFDerivAt.comp_hasDerivAt (Θ.ofLp j) hUd
  have hOψ : HasDerivAt (fun s => Oop (Uop (updateCoord Θ j s) (zeroKet m)))
      (Oop (partialDeriv j Uop Θ (zeroKet m))) (Θ.ofLp j) :=
    ((Oop.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (Θ.ofLp j) hψ)
  have hinner := hψ.inner ℂ hOψ
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (Θ.ofLp j) hinner
  apply partialDeriv_eq_of_hasDerivAt
  simpa only [Function.comp_def, localModelFn, obsExpectation, updateCoord_self,
    ContinuousLinearMap.comp_apply, Complex.reCLM_apply] using hre

/-- First partial derivative bound `|∂_j f_k(Θ, x)| ≤ 2 c`. -/
theorem abs_partialDeriv_localModelFn_le (k : Fin m) (j : Fin p)
    (Θ : EuclideanSpace ℝ (Fin p)) (x : X) :
    |partialDeriv j (fun θ => C.localModelFn k θ x) Θ| ≤ 2 * C.derivBound := by
  rw [C.partialDeriv_localModelFn_eq k j Θ x]
  let Uop := fun θ =>
    Matrix.toEuclideanCLM (𝕜 := ℂ) (circuitUnitary C.layers θ x).1
  let Oop := Matrix.toEuclideanCLM (𝕜 := ℂ) (C.obs k)
  have hψ : ‖Uop Θ (zeroKet m)‖ = 1 := norm_toEuclideanCLM_unitary_zeroKet _
  have hc0 : 0 ≤ C.derivBound := le_of_lt C.derivBound_pos
  have hdψ : ‖partialDeriv j Uop Θ (zeroKet m)‖ ≤ C.derivBound := by
    calc
      ‖partialDeriv j Uop Θ (zeroKet m)‖
        ≤ ‖partialDeriv j Uop Θ‖ * ‖zeroKet m‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖partialDeriv j Uop Θ‖ := by rw [norm_zeroKet, mul_one]
      _ ≤ C.derivBound := C.norm_partialDeriv_unitary_le j Θ x
  have hO : ‖Oop‖ ≤ 1 := C.obs_norm_le k
  have h1 : ‖⟪Uop Θ (zeroKet m), Oop (partialDeriv j Uop Θ (zeroKet m))⟫_ℂ‖ ≤ C.derivBound := by
    calc
      ‖⟪Uop Θ (zeroKet m), Oop (partialDeriv j Uop Θ (zeroKet m))⟫_ℂ‖
        ≤ ‖Uop Θ (zeroKet m)‖ * ‖Oop (partialDeriv j Uop Θ (zeroKet m))‖ := norm_inner_le_norm _ _
      _ ≤ 1 * (‖Oop‖ * ‖partialDeriv j Uop Θ (zeroKet m)‖) := by
          rw [hψ]; gcongr; exact Oop.le_opNorm _
      _ ≤ 1 * (1 * C.derivBound) := by gcongr
      _ = C.derivBound := by ring
  have h2 : ‖⟪partialDeriv j Uop Θ (zeroKet m), Oop (Uop Θ (zeroKet m))⟫_ℂ‖ ≤ C.derivBound := by
    calc
      ‖⟪partialDeriv j Uop Θ (zeroKet m), Oop (Uop Θ (zeroKet m))⟫_ℂ‖
        ≤ ‖partialDeriv j Uop Θ (zeroKet m)‖ * ‖Oop (Uop Θ (zeroKet m))‖ := norm_inner_le_norm _ _
      _ ≤ C.derivBound * (‖Oop‖ * ‖Uop Θ (zeroKet m)‖) := by
          gcongr; exact Oop.le_opNorm _
      _ ≤ C.derivBound * (1 * 1) := by rw [hψ]; gcongr
      _ = C.derivBound := by ring
  calc
    |(⟪Uop Θ (zeroKet m), Oop (partialDeriv j Uop Θ (zeroKet m))⟫_ℂ +
        ⟪partialDeriv j Uop Θ (zeroKet m), Oop (Uop Θ (zeroKet m))⟫_ℂ).re|
      ≤ ‖⟪Uop Θ (zeroKet m), Oop (partialDeriv j Uop Θ (zeroKet m))⟫_ℂ +
          ⟪partialDeriv j Uop Θ (zeroKet m), Oop (Uop Θ (zeroKet m))⟫_ℂ‖ :=
        Complex.abs_re_le_norm _
    _ ≤ ‖⟪Uop Θ (zeroKet m), Oop (partialDeriv j Uop Θ (zeroKet m))⟫_ℂ‖ +
          ‖⟪partialDeriv j Uop Θ (zeroKet m), Oop (Uop Θ (zeroKet m))⟫_ℂ‖ :=
        norm_add_le _ _
    _ ≤ C.derivBound + C.derivBound := add_le_add h1 h2
    _ = 2 * C.derivBound := by ring

/-- Second partial derivative bound `|∂_i ∂_j f_k(Θ, x)| ≤ 2 c (1 + c)`. -/
theorem abs_partialDeriv₂_localModelFn_le (k : Fin m) (i j : Fin p)
    (Θ : EuclideanSpace ℝ (Fin p)) (x : X) :
    |partialDeriv₂ i j (fun θ => C.localModelFn k θ x) Θ| ≤
      2 * C.derivBound * (1 + C.derivBound) := by
  let Uop := fun θ =>
    Matrix.toEuclideanCLM (𝕜 := ℂ) (circuitUnitary C.layers θ x).1
  let Oop := Matrix.toEuclideanCLM (𝕜 := ℂ) (C.obs k)
  let ev : (Cslib.Quantum.Qubits m →L[ℂ] Cslib.Quantum.Qubits m) →L[ℝ] Cslib.Quantum.Qubits m :=
    (ContinuousLinearMap.apply ℂ (Cslib.Quantum.Qubits m) (zeroKet m)).restrictScalars ℝ
  have hUdiff : Differentiable ℝ Uop := (C.contDiff_unitary x).differentiable (by decide)
  have hUd_diff : Differentiable ℝ (partialDeriv j Uop) :=
    (contDiff_partialDeriv (C.contDiff_unitary x) (m := 1) (by decide) j).differentiable
      (by decide)
  have hUi : HasDerivAt (fun s => Uop (updateCoord Θ i s) (zeroKet m))
      (partialDeriv i Uop Θ (zeroKet m)) (Θ.ofLp i) :=
    ev.hasFDerivAt.comp_hasDerivAt (Θ.ofLp i) (hasDerivAt_updateCoord_partialDeriv (hUdiff Θ) i)
  have hUij : HasDerivAt (fun s => partialDeriv j Uop (updateCoord Θ i s) (zeroKet m))
      (partialDeriv₂ i j Uop Θ (zeroKet m)) (Θ.ofLp i) := by
    rw [partialDeriv₂_eq]
    exact ev.hasFDerivAt.comp_hasDerivAt (Θ.ofLp i)
      (hasDerivAt_updateCoord_partialDeriv (hUd_diff Θ) i)
  have hOUi : HasDerivAt (fun s => Oop (Uop (updateCoord Θ i s) (zeroKet m)))
      (Oop (partialDeriv i Uop Θ (zeroKet m))) (Θ.ofLp i) :=
    (Oop.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (Θ.ofLp i) hUi
  have hOUij : HasDerivAt (fun s => Oop (partialDeriv j Uop (updateCoord Θ i s) (zeroKet m)))
      (Oop (partialDeriv₂ i j Uop Θ (zeroKet m))) (Θ.ofLp i) :=
    (Oop.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (Θ.ofLp i) hUij
  have hsum : HasDerivAt
      (fun s => ⟪Uop (updateCoord Θ i s) (zeroKet m),
          Oop (partialDeriv j Uop (updateCoord Θ i s) (zeroKet m))⟫_ℂ +
        ⟪partialDeriv j Uop (updateCoord Θ i s) (zeroKet m),
          Oop (Uop (updateCoord Θ i s) (zeroKet m))⟫_ℂ)
      ((⟪Uop Θ (zeroKet m), Oop (partialDeriv₂ i j Uop Θ (zeroKet m))⟫_ℂ +
          ⟪partialDeriv i Uop Θ (zeroKet m), Oop (partialDeriv j Uop Θ (zeroKet m))⟫_ℂ) +
        (⟪partialDeriv j Uop Θ (zeroKet m), Oop (partialDeriv i Uop Θ (zeroKet m))⟫_ℂ +
          ⟪partialDeriv₂ i j Uop Θ (zeroKet m), Oop (Uop Θ (zeroKet m))⟫_ℂ)) (Θ.ofLp i) := by
    have ha := hUi.inner ℂ hOUij
    have hb := hUij.inner ℂ hOUi
    simpa only [updateCoord_self] using ha.fun_add hb
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (Θ.ofLp i) hsum
  have hfeq : (fun s => partialDeriv j (fun θ => C.localModelFn k θ x) (updateCoord Θ i s)) =
      fun s => (⟪Uop (updateCoord Θ i s) (zeroKet m),
          Oop (partialDeriv j Uop (updateCoord Θ i s) (zeroKet m))⟫_ℂ +
        ⟪partialDeriv j Uop (updateCoord Θ i s) (zeroKet m),
          Oop (Uop (updateCoord Θ i s) (zeroKet m))⟫_ℂ).re :=
    funext fun s => C.partialDeriv_localModelFn_eq k j (updateCoord Θ i s) x
  have hderiv : partialDeriv₂ i j (fun θ => C.localModelFn k θ x) Θ =
      ((⟪Uop Θ (zeroKet m), Oop (partialDeriv₂ i j Uop Θ (zeroKet m))⟫_ℂ +
          ⟪partialDeriv i Uop Θ (zeroKet m), Oop (partialDeriv j Uop Θ (zeroKet m))⟫_ℂ) +
        (⟪partialDeriv j Uop Θ (zeroKet m), Oop (partialDeriv i Uop Θ (zeroKet m))⟫_ℂ +
          ⟪partialDeriv₂ i j Uop Θ (zeroKet m), Oop (Uop Θ (zeroKet m))⟫_ℂ)).re := by
    rw [partialDeriv₂_eq]
    apply partialDeriv_eq_of_hasDerivAt
    rw [hfeq]
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, Complex.reCLM_apply] using hre
  rw [hderiv]
  have hψ : ‖Uop Θ (zeroKet m)‖ = 1 := norm_toEuclideanCLM_unitary_zeroKet _
  have hO : ‖Oop‖ ≤ 1 := C.obs_norm_le k
  have hdi : ‖partialDeriv i Uop Θ (zeroKet m)‖ ≤ C.derivBound :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (by rw [norm_zeroKet, mul_one]; exact C.norm_partialDeriv_unitary_le i Θ x)
  have hdj : ‖partialDeriv j Uop Θ (zeroKet m)‖ ≤ C.derivBound :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (by rw [norm_zeroKet, mul_one]; exact C.norm_partialDeriv_unitary_le j Θ x)
  have hdij : ‖partialDeriv₂ i j Uop Θ (zeroKet m)‖ ≤ C.derivBound :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (by rw [norm_zeroKet, mul_one]; exact C.norm_partialDeriv₂_unitary_le i j Θ x)
  have hpair (u v : Cslib.Quantum.Qubits m) {a b : ℝ} (hu : ‖u‖ ≤ a) (hv : ‖v‖ ≤ b)
      (ha : 0 ≤ a) (hb : 0 ≤ b) : ‖⟪u, Oop v⟫_ℂ‖ ≤ a * b := by
    calc
      ‖⟪u, Oop v⟫_ℂ‖ ≤ ‖u‖ * ‖Oop v‖ := norm_inner_le_norm _ _
      _ ≤ ‖u‖ * (‖Oop‖ * ‖v‖) := by gcongr; exact Oop.le_opNorm _
      _ ≤ a * (1 * b) := by gcongr
      _ = a * b := by ring
  have hc0 : 0 ≤ C.derivBound := le_of_lt C.derivBound_pos
  have ht1 : ‖⟪Uop Θ (zeroKet m), Oop (partialDeriv₂ i j Uop Θ (zeroKet m))⟫_ℂ‖ ≤
      1 * C.derivBound := hpair _ _ hψ.le hdij zero_le_one hc0
  have ht2 : ‖⟪partialDeriv i Uop Θ (zeroKet m), Oop (partialDeriv j Uop Θ (zeroKet m))⟫_ℂ‖ ≤
      C.derivBound * C.derivBound := hpair _ _ hdi hdj hc0 hc0
  have ht3 : ‖⟪partialDeriv j Uop Θ (zeroKet m), Oop (partialDeriv i Uop Θ (zeroKet m))⟫_ℂ‖ ≤
      C.derivBound * C.derivBound := hpair _ _ hdj hdi hc0 hc0
  have ht4 : ‖⟪partialDeriv₂ i j Uop Θ (zeroKet m), Oop (Uop Θ (zeroKet m))⟫_ℂ‖ ≤
      C.derivBound * 1 := hpair _ _ hdij hψ.le hc0 zero_le_one
  calc
    |((⟪Uop Θ (zeroKet m), Oop (partialDeriv₂ i j Uop Θ (zeroKet m))⟫_ℂ +
          ⟪partialDeriv i Uop Θ (zeroKet m), Oop (partialDeriv j Uop Θ (zeroKet m))⟫_ℂ) +
        (⟪partialDeriv j Uop Θ (zeroKet m), Oop (partialDeriv i Uop Θ (zeroKet m))⟫_ℂ +
          ⟪partialDeriv₂ i j Uop Θ (zeroKet m), Oop (Uop Θ (zeroKet m))⟫_ℂ)).re|
      ≤ ‖(⟪Uop Θ (zeroKet m), Oop (partialDeriv₂ i j Uop Θ (zeroKet m))⟫_ℂ +
            ⟪partialDeriv i Uop Θ (zeroKet m), Oop (partialDeriv j Uop Θ (zeroKet m))⟫_ℂ) +
          (⟪partialDeriv j Uop Θ (zeroKet m), Oop (partialDeriv i Uop Θ (zeroKet m))⟫_ℂ +
            ⟪partialDeriv₂ i j Uop Θ (zeroKet m), Oop (Uop Θ (zeroKet m))⟫_ℂ)‖ :=
        Complex.abs_re_le_norm _
    _ ≤ (‖⟪Uop Θ (zeroKet m), Oop (partialDeriv₂ i j Uop Θ (zeroKet m))⟫_ℂ‖ +
            ‖⟪partialDeriv i Uop Θ (zeroKet m), Oop (partialDeriv j Uop Θ (zeroKet m))⟫_ℂ‖) +
          (‖⟪partialDeriv j Uop Θ (zeroKet m), Oop (partialDeriv i Uop Θ (zeroKet m))⟫_ℂ‖ +
            ‖⟪partialDeriv₂ i j Uop Θ (zeroKet m), Oop (Uop Θ (zeroKet m))⟫_ℂ‖) :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))
    _ ≤ (1 * C.derivBound + C.derivBound * C.derivBound) +
          (C.derivBound * C.derivBound + C.derivBound * 1) :=
        add_le_add (add_le_add ht1 ht2) (add_le_add ht3 ht4)
    _ = 2 * C.derivBound * (1 + C.derivBound) := by ring

/-- Partial derivative of `modelFn` restricted to the reverse light cone of `j`. -/
theorem partialDeriv_modelFn_eq_sum_revLightCone (j : Fin p)
    (Θ : EuclideanSpace ℝ (Fin p)) (x : X) :
    partialDeriv j (fun θ => C.modelFn θ x) Θ =
      (1 / Real.sqrt m) * ∑ k ∈ C.revLightCone j,
        partialDeriv j (fun θ => C.localModelFn k θ x) Θ := by
  have heq : (fun θ => C.modelFn θ x) =
      fun θ => (1 / Real.sqrt m) • ∑ k : Fin m, C.localModelFn k θ x :=
    funext fun θ => C.modelFn_eq_sum_localModelFn θ x
  rw [heq, partialDeriv_const_smul _ (DifferentiableAt.fun_sum fun k _ =>
    ((C.contDiff_localModelFn k x).differentiable (by decide)) Θ),
    partialDeriv_sum _ _ (fun k _ =>
      ((C.contDiff_localModelFn k x).differentiable (by decide)) Θ)]
  simp only [smul_eq_mul]
  congr 1
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
  exact C.partialDeriv_localModelFn_eq_zero_of_notMem_lightCone
    (fun h => hk (C.mem_revLightCone.mpr h)) Θ x

/-- Active-triple decomposition of the tangent kernel (`eq:kxx'`):
`K_Θ(x, x') = (1 / m) ∑_{(k, k', j) ∈ Γ} ∂_j f_k(Θ, x) ∂_j f_{k'}(Θ, x')`. -/
theorem tangentKernel_eq_sum_activeTriples (Θ : EuclideanSpace ℝ (Fin p)) (x x' : X) :
    tangentKernel C.modelFn Θ x x' =
      (1 / (m : ℝ)) * ∑ t ∈ C.activeTriples,
        partialDeriv t.2.2 (fun θ => C.localModelFn t.1 θ x) Θ *
          partialDeriv t.2.2 (fun θ => C.localModelFn t.2.1 θ x') Θ := by
  have hx := ((C.contDiff_modelFn x).differentiable (by decide)) Θ
  have hx' := ((C.contDiff_modelFn x').differentiable (by decide)) Θ
  rw [tangentKernel_eq_sum_partialDeriv hx hx']
  have h1 :
      ∑ j : Fin p, partialDeriv j (fun θ => C.modelFn θ x) Θ *
          partialDeriv j (fun θ => C.modelFn θ x') Θ =
        (1 / (m : ℝ)) * ∑ j : Fin p,
          (∑ k ∈ C.revLightCone j, partialDeriv j (fun θ => C.localModelFn k θ x) Θ) *
            (∑ k' ∈ C.revLightCone j, partialDeriv j (fun θ => C.localModelFn k' θ x') Θ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [C.partialDeriv_modelFn_eq_sum_revLightCone j Θ x,
      C.partialDeriv_modelFn_eq_sum_revLightCone j Θ x']
    have hsq : (1 / Real.sqrt m) * (1 / Real.sqrt m) = 1 / (m : ℝ) := by
      rw [one_div_mul_one_div, Real.mul_self_sqrt (Nat.cast_nonneg m)]
    calc
      (1 / Real.sqrt m * ∑ k ∈ C.revLightCone j, partialDeriv j (fun θ => C.localModelFn k θ x) Θ) *
          (1 / Real.sqrt m *
            ∑ k' ∈ C.revLightCone j, partialDeriv j (fun θ => C.localModelFn k' θ x') Θ)
        = ((1 / Real.sqrt m) * (1 / Real.sqrt m)) *
            ((∑ k ∈ C.revLightCone j, partialDeriv j (fun θ => C.localModelFn k θ x) Θ) *
              (∑ k' ∈ C.revLightCone j, partialDeriv j (fun θ => C.localModelFn k' θ x') Θ)) := by
          ring
      _ = (1 / (m : ℝ)) *
            ((∑ k ∈ C.revLightCone j, partialDeriv j (fun θ => C.localModelFn k θ x) Θ) *
              (∑ k' ∈ C.revLightCone j, partialDeriv j (fun θ => C.localModelFn k' θ x') Θ)) := by
          rw [hsq]
  rw [h1]
  congr 1
  have h2 :
      ∑ j : Fin p,
          (∑ k ∈ C.revLightCone j, partialDeriv j (fun θ => C.localModelFn k θ x) Θ) *
            (∑ k' ∈ C.revLightCone j, partialDeriv j (fun θ => C.localModelFn k' θ x') Θ) =
        ∑ k : Fin m, ∑ k' : Fin m, ∑ j : Fin p,
          if j ∈ C.lightCone k ∧ j ∈ C.lightCone k' then
            partialDeriv j (fun θ => C.localModelFn k θ x) Θ *
              partialDeriv j (fun θ => C.localModelFn k' θ x') Θ
          else 0 := by
    calc
      ∑ j : Fin p,
          (∑ k ∈ C.revLightCone j, partialDeriv j (fun θ => C.localModelFn k θ x) Θ) *
            (∑ k' ∈ C.revLightCone j, partialDeriv j (fun θ => C.localModelFn k' θ x') Θ)
        = ∑ j : Fin p, ∑ k ∈ C.revLightCone j, ∑ k' ∈ C.revLightCone j,
            partialDeriv j (fun θ => C.localModelFn k θ x) Θ *
              partialDeriv j (fun θ => C.localModelFn k' θ x') Θ := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]
      _ = ∑ j : Fin p, ∑ k : Fin m, ∑ k' : Fin m,
            if j ∈ C.lightCone k ∧ j ∈ C.lightCone k' then
              partialDeriv j (fun θ => C.localModelFn k θ x) Θ *
                partialDeriv j (fun θ => C.localModelFn k' θ x') Θ
            else 0 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [revLightCone, Finset.sum_filter]
          refine Finset.sum_congr rfl fun k _ => ?_
          split_ifs with hk
          · rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun k' _ => by simp [hk]
          · symm
            exact Finset.sum_eq_zero fun k' _ => by simp [hk]
      _ = ∑ k : Fin m, ∑ k' : Fin m, ∑ j : Fin p,
            if j ∈ C.lightCone k ∧ j ∈ C.lightCone k' then
              partialDeriv j (fun θ => C.localModelFn k θ x) Θ *
                partialDeriv j (fun θ => C.localModelFn k' θ x') Θ
            else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_comm
  rw [h2]
  unfold activeTriples
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_prod_type]

end GeometricallyLocalPQC

end QuantumCircuit

end Papers.arxiv_2202_08232
