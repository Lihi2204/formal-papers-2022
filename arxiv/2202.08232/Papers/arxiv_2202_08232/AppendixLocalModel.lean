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

public import Papers.arxiv_2202_08232.TwoLayerCycle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exact Light-Cone Reduction and Appendix A Local Model Function

This module formalizes Equation `eq:Ex-Geom-Local` (Section 3) and Lemmas 2 and 3
(`lem:compute-fk`, `lem:phi-psi`) from Appendix A of Abedi, Beigi, and Taghavi, *Quantum Lazy
Training* (`arXiv:2202.08232`):

* `twoLayerLightConeUnitary` and `twoLayerCycle_lightCone_reduction` (`eq:Ex-Geom-Local`): exact
  reduction of `U(Θ, x)† Z_k U(Θ, x)` on all `m` qubits to the 3-qubit light cone `{k-1, k, k+1}`
  modulo `m`.
* `ketThetaX`, `ketThetaX_eq_rotX_rotY` (`eq:theta,x`), and `ketThetaBS`: auxiliary single-qubit
  states on `EuclideanSpace ℂ Bool`.
* `lemma_phi_psi_part1` and `lemma_phi_psi_part2` (Lemma 3, `lem:phi-psi`): exact trigonometric
  overlap identities.
* `lemma_compute_fk` (Lemma 2, `lem:compute-fk`): exact closed-form formula for the local observable
  expectation `f_k(Θ, x)` of the `L = 2` cycle parameterized quantum circuit on `m ≥ 3` qubits.
-/

public section

namespace Papers.arxiv_2202_08232

open Matrix Finset Cslib.Quantum
open scoped InnerProductSpace RealInnerProductSpace

/-! ### Exact light-cone reduction (`eq:Ex-Geom-Local`) -/

/-- The 3-qubit light-cone unitary `V_k(Θ, x)` on qubits `{k-1, k, k+1}` from `eq:Ex-Geom-Local`.
-/
noncomputable def twoLayerLightConeUnitary {m : ℕ} (hm : 3 ≤ m) {X : Type*} (enc : X → Fin m → ℝ)
    (k : Fin m) (Θ : EuclideanSpace ℝ (Fin (2 * m))) (x : X) :
    Matrix.unitaryGroup (Fin m → Bool) ℂ :=
  let kp := cycPrev hm k
  let kn := cycNext hm k
  Cslib.Quantum.place (singleWire k) (rotXGate (Θ.ofLp (param2 m k))) *
    Cslib.Quantum.place (pairWire (cycNext_ne_self hm k).symm) czGate *
    Cslib.Quantum.place (pairWire (cycNext_ne_self hm kp).symm) czGate *
    Cslib.Quantum.place (singleWire kn) (rotXGate (Θ.ofLp (param1 m kn))) *
    Cslib.Quantum.place (singleWire k) (rotXGate (Θ.ofLp (param1 m k))) *
    Cslib.Quantum.place (singleWire kp) (rotXGate (Θ.ofLp (param1 m kp))) *
    Cslib.Quantum.place (singleWire kn) (rotYGate (enc x kn)) *
    Cslib.Quantum.place (singleWire k) (rotYGate (enc x k)) *
    Cslib.Quantum.place (singleWire kp) (rotYGate (enc x kp))

theorem twoLayerLightConeUnitary_eq {m : ℕ} (hm : 3 ≤ m) {X : Type*} (enc : X → Fin m → ℝ)
    (k : Fin m) (Θ : EuclideanSpace ℝ (Fin (2 * m))) (x : X) :
    let kp := cycPrev hm k
    let kn := cycNext hm k
    twoLayerLightConeUnitary hm enc k Θ x =
      Cslib.Quantum.place (singleWire k) (rotXGate (Θ.ofLp (param2 m k))) *
        Cslib.Quantum.place (pairWire (cycNext_ne_self hm k).symm) czGate *
        Cslib.Quantum.place (pairWire (cycNext_ne_self hm kp).symm) czGate *
        Cslib.Quantum.place (singleWire kn) (rotXGate (Θ.ofLp (param1 m kn))) *
        Cslib.Quantum.place (singleWire k) (rotXGate (Θ.ofLp (param1 m k))) *
        Cslib.Quantum.place (singleWire kp) (rotXGate (Θ.ofLp (param1 m kp))) *
        Cslib.Quantum.place (singleWire kn) (rotYGate (enc x kn)) *
        Cslib.Quantum.place (singleWire k) (rotYGate (enc x k)) *
        Cslib.Quantum.place (singleWire kp) (rotYGate (enc x kp)) := by
  rfl

/-- Helper: filtering a commuting product over `List.finRange m` onto a list of distinct qubits. -/
private theorem finRange_commute_filter_prod {m : ℕ} {M : Type*} [Monoid M]
    (f : Fin m → M) (hcomm : ∀ a b, f a * f b = f b * f a) (p : Fin m → Bool)
    (ks : List (Fin m)) (hnd : ks.Nodup) (hiff : ∀ a : Fin m, p a = true ↔ a ∈ ks) :
    (((List.finRange m).filter p).map f).prod = (ks.map f).prod := by
  have hnd1 : ((List.finRange m).filter p).Nodup := (List.nodup_finRange m).filter p
  have hperm : ((List.finRange m).filter p).Perm ks := by
    rw [List.perm_ext_iff_of_nodup hnd1 hnd]
    intro a
    simp [List.mem_filter, List.mem_finRange, hiff]
  have hperm_map : (((List.finRange m).filter p).map f).Perm (ks.map f) := hperm.map f
  have hcomm_prod : ∀ {l₁ l₂ : List M}, l₁.Perm l₂ →
      (∀ x ∈ l₁, ∀ y ∈ l₁, x * y = y * x) → l₁.prod = l₂.prod := by
    intro l₁ l₂ hp
    induction hp with
    | nil => intro _; rfl
    | cons x _ ih =>
      intro hc
      simp only [List.prod_cons]
      rw [ih fun a ha b hb => hc a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb)]
    | swap x y l =>
      intro hc
      simp only [List.prod_cons, ← mul_assoc]
      rw [hc y List.mem_cons_self x (List.mem_cons_of_mem y List.mem_cons_self)]
    | trans hp₁ hp₂ ih₁ ih₂ =>
      intro hc
      rw [ih₁ hc, ih₂ fun a ha b hb => hc a (hp₁.mem_iff.mpr ha) b (hp₁.mem_iff.mpr hb)]
  exact hcomm_prod hperm_map fun x hx y hy => by
    rcases List.mem_map.mp hx with ⟨a, _, rfl⟩
    rcases List.mem_map.mp hy with ⟨b, _, rfl⟩
    exact hcomm a b

/-- **Equation `eq:Ex-Geom-Local` (`main.tex` L337-351)**:
For the `L = 2` cycle circuit on `m ≥ 3` qubits, `U(Θ, x)† Z_k U(Θ, x)` equals the conjugation of
`Z_k` by the 3-qubit light-cone unitary `twoLayerLightConeUnitary hm enc k Θ x`. -/
theorem twoLayerCycle_lightCone_reduction {m : ℕ} (hm : 3 ≤ m) {X : Type*}
    (enc : X → Fin m → ℝ) (k : Fin m) (Θ : EuclideanSpace ℝ (Fin (2 * m))) (x : X) :
    let U := circuitUnitary (twoLayerCycleLayers hm enc) Θ x
    let Zk := (Cslib.Quantum.place (singleWire k) Cslib.Quantum.Gate.pauliZ).1
    let Vk := twoLayerLightConeUnitary hm enc k Θ x
    U.1ᴴ * Zk * U.1 = Vk.1ᴴ * Zk * Vk.1 := by
  intro U Zk Vk
  let kp := cycPrev hm k
  let kn := cycNext hm k
  have hZk_supp : SupportedOn ({k} : Finset (Fin m)) Zk := by
    rw [← image_singleWire k]
    exact supportedOn_place (singleWire k) Cslib.Quantum.Gate.pauliZ
  -- Step 1: The final CZ layer commutes with `Z_k` and cancels completely.
  have hCZ_comm_Zk :
      ((czCycleLayer hm (X := X)).unitary Θ x).1ᴴ * Zk *
        ((czCycleLayer hm (X := X)).unitary Θ x).1 = Zk := by
    have hstep : ∀ l : List (Fin m),
        (((l.map fun q =>
          Cslib.Quantum.place (pairWire (cycNext_ne_self hm q).symm) czGate).prod).1)ᴴ * Zk *
          ((l.map fun q =>
            Cslib.Quantum.place (pairWire (cycNext_ne_self hm q).symm) czGate).prod).1 = Zk := by
      intro l
      induction l with
      | nil => simp
      | cons q rest ih =>
        let G := Cslib.Quantum.place (pairWire (cycNext_ne_self hm q).symm) czGate
        have hGcomm : G.1 * Zk = Zk * G.1 :=
          commute_of_isDiag (place_czGate_apply (cycNext_ne_self hm q).symm) (place_pauliZ_apply k)
        have hGunit : G.1ᴴ * G.1 = 1 := by
          simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp G.2
        have hGconj : G.1ᴴ * Zk * G.1 = Zk := by
          rw [Matrix.mul_assoc G.1ᴴ Zk G.1, ← hGcomm, ← Matrix.mul_assoc, hGunit, Matrix.one_mul]
        simp only [List.map_cons, List.prod_cons, Submonoid.coe_mul, Matrix.conjTranspose_mul]
        calc
          _ = ((rest.map fun q =>
                Cslib.Quantum.place (pairWire (cycNext_ne_self hm q).symm) czGate).prod).1ᴴ *
                (G.1ᴴ * Zk * G.1) *
                ((rest.map fun q =>
                  Cslib.Quantum.place (pairWire (cycNext_ne_self hm q).symm) czGate).prod).1 := by
              simp only [G, Matrix.mul_assoc]
          _ = Zk := by rw [hGconj]; exact ih
    rw [LocalLayer.unitary_eq_prod]
    simpa only [czCycleLayer_gates, List.map_map, Function.comp_def, czCycleGate_unitary] using
      hstep (List.finRange m)
  -- Step 2: Second `R_X` layer reduces to the single gate `R_{X_k}(θ_{m+k})`.
  have hL3 := (rxLayer hm (param2 m) (X := X)).conj_eq_hit hZk_supp Θ x
  let rx2k := Cslib.Quantum.place (singleWire k) (rotXGate (Θ.ofLp (param2 m k)))
  have hL3_hit :
      (((rxLayer hm (param2 m) (X := X)).gates.filter
          fun g => decide (¬Disjoint g.support {k})).map fun g => g.unitary Θ x).prod = rx2k := by
    simp only [rxLayer_gates, List.filter_map, List.map_map, Function.comp_def,
      rxParamGate_support, rxParamGate_unitary]
    refine (finRange_commute_filter_prod
      (fun q => Cslib.Quantum.place (singleWire q) (rotXGate (Θ.ofLp (param2 m q))))
      (fun a b => singleGate_commute _ _ (fun h => by subst h; rfl))
      _ [k] (List.nodup_singleton k) (fun a => by simp)).trans ?_
    simp [rx2k]
  let A3 := rx2k.1ᴴ * Zk * rx2k.1
  have hA3_supp : SupportedOn ({k} : Finset (Fin m)) A3 := by
    have hrx2_supp : SupportedOn ({k} : Finset (Fin m)) rx2k.1 := by
      rw [← image_singleWire k]
      exact supportedOn_place (singleWire k) _
    exact (hrx2_supp.conjTranspose.mul hZk_supp).mul hrx2_supp
  -- Step 3: First `CZ` layer reduces to `CZ_{k, k+1} * CZ_{k-1, k}` and expands support to `S3`.
  have hL2 := (czCycleLayer hm (X := X)).conj_eq_hit hA3_supp Θ x
  let czPair := Cslib.Quantum.place (pairWire (cycNext_ne_self hm k).symm) czGate *
    Cslib.Quantum.place (pairWire (cycNext_ne_self hm kp).symm) czGate
  have hL2_hit :
      (((czCycleLayer hm (X := X)).gates.filter
          fun g => decide (¬Disjoint g.support {k})).map fun g => g.unitary Θ x).prod = czPair := by
    simp only [czCycleLayer_gates, List.filter_map, List.map_map, Function.comp_def,
      czCycleGate_support, czCycleGate_unitary]
    have hnd : ([k, kp] : List (Fin m)).Nodup := by
      simp [kp, (cycPrev_ne_self hm k).symm]
    refine (finRange_commute_filter_prod
      (fun q => Cslib.Quantum.place (pairWire (cycNext_ne_self hm q).symm) czGate)
      (fun a b => Subtype.ext <| commute_of_isDiag
        (place_czGate_apply (cycNext_ne_self hm a).symm)
        (place_czGate_apply (cycNext_ne_self hm b).symm))
      _ [k, kp] hnd (fun a => by
        simp only [decide_eq_true_eq, Finset.not_disjoint_iff, Finset.mem_singleton,
          Finset.mem_insert, List.mem_cons, List.not_mem_nil, or_false]
        constructor
        · rintro ⟨w, hw, rfl⟩
          rcases hw with rfl | rfl
          · exact Or.inl rfl
          · right; exact (cycPrev_cycNext hm a).symm
        · rintro (ha | ha)
          · subst ha; exact ⟨a, Or.inl rfl, rfl⟩
          · subst ha; exact ⟨k, Or.inr (cycNext_cycPrev hm k).symm, rfl⟩)).trans ?_
    simp [czPair]
  let S3 : Finset (Fin m) := {kn, k, kp}
  have hA2_supp : SupportedOn S3 (czPair.1ᴴ * A3 * czPair.1) := by
    have hS3_sub : stepNhd (cycleGraph m hm) {k} ⊆ S3 := by
      intro v hv
      rw [mem_stepNhd] at hv
      rcases hv with hv | ⟨u, hu, hadj⟩
      · rw [Finset.mem_singleton] at hv; subst v; simp [S3]
      · rw [Finset.mem_singleton] at hu; subst u
        rw [cycleGraph_adj] at hadj
        rcases hadj with rfl | h
        · simp [S3, kn]
        · have hvkp : v = kp :=
            (cycPrev_cycNext hm v).symm.trans (congrArg (cycPrev hm) h.symm)
          subst hvkp; simp [S3]
    have h2' := hL2.2
    rw [hL2.1, hL2_hit] at h2'
    exact h2'.mono hS3_sub
  -- Step 4: First `R_X` layer reduces to `{k+1, k, k-1}` and preserves support `S3`.
  have hL1 := (rxLayer hm (param1 m) (X := X)).conj_eq_hit hA2_supp Θ x
  let rx1Triple :=
    Cslib.Quantum.place (singleWire kn) (rotXGate (Θ.ofLp (param1 m kn))) *
    Cslib.Quantum.place (singleWire k) (rotXGate (Θ.ofLp (param1 m k))) *
    Cslib.Quantum.place (singleWire kp) (rotXGate (Θ.ofLp (param1 m kp)))
  have hnd3 : ([kn, k, kp] : List (Fin m)).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true]
    exact ⟨⟨cycNext_ne_self hm k, (cycPrev_ne_cycNext hm k).symm⟩, (cycPrev_ne_self hm k).symm⟩
  have hL1_hit :
      (((rxLayer hm (param1 m) (X := X)).gates.filter
          fun g => decide (¬Disjoint g.support S3)).map fun g => g.unitary Θ x).prod =
        rx1Triple := by
    simp only [rxLayer_gates, List.filter_map, List.map_map, Function.comp_def,
      rxParamGate_support, rxParamGate_unitary]
    refine (finRange_commute_filter_prod
      (fun q => Cslib.Quantum.place (singleWire q) (rotXGate (Θ.ofLp (param1 m q))))
      (fun a b => singleGate_commute _ _ (fun h => by subst h; rfl))
      _ [kn, k, kp] hnd3 (fun a => by simp [S3, Finset.disjoint_singleton_left])).trans ?_
    simp [rx1Triple, mul_assoc]
  let A1 := rx1Triple.1ᴴ * (czPair.1ᴴ * A3 * czPair.1) * rx1Triple.1
  have hA1_supp : SupportedOn S3 A1 := by
    have hrx_s (q : Fin m) (hq : q ∈ S3) :
        SupportedOn S3 (Cslib.Quantum.place (singleWire q) (rotXGate (Θ.ofLp (param1 m q)))).1 := by
      have hsub : Finset.univ.image (singleWire q) ⊆ S3 := by
        rw [image_singleWire]
        exact Finset.singleton_subset_iff.mpr hq
      exact (supportedOn_place (singleWire q) _).mono hsub
    have hrx1_supp : SupportedOn S3 rx1Triple.1 := by
      simp only [rx1Triple, Submonoid.coe_mul]
      exact ((hrx_s kn (by simp [S3])).mul (hrx_s k (by simp [S3]))).mul (hrx_s kp (by simp [S3]))
    exact (hrx1_supp.conjTranspose.mul hA2_supp).mul hrx1_supp
  -- Step 5: Encoding layer reduces to `{k+1, k, k-1}`.
  have hL0 := (encLayer hm enc).conj_eq_hit hA1_supp Θ x
  let encTriple :=
    Cslib.Quantum.place (singleWire kn) (rotYGate (enc x kn)) *
    Cslib.Quantum.place (singleWire k) (rotYGate (enc x k)) *
    Cslib.Quantum.place (singleWire kp) (rotYGate (enc x kp))
  have hL0_hit :
      (((encLayer hm enc).gates.filter
          fun g => decide (¬Disjoint g.support S3)).map fun g => g.unitary Θ x).prod =
        encTriple := by
    simp only [encLayer_gates, List.filter_map, List.map_map, Function.comp_def,
      encGate_support, encGate_unitary]
    refine (finRange_commute_filter_prod
      (fun q => Cslib.Quantum.place (singleWire q) (rotYGate (enc x q)))
      (fun a b => singleGate_commute _ _ (fun h => by subst h; rfl))
      _ [kn, k, kp] hnd3 (fun a => by simp [S3, Finset.disjoint_singleton_left])).trans ?_
    simp [encTriple, mul_assoc]
  -- Assemble the 5 layer reductions cleanly.
  have hU_expand :
      U.1ᴴ * Zk * U.1 =
        ((encLayer hm enc).unitary Θ x).1ᴴ *
          (((rxLayer hm (param1 m) (X := X)).unitary Θ x).1ᴴ *
            (((czCycleLayer hm (X := X)).unitary Θ x).1ᴴ *
              (((rxLayer hm (param2 m) (X := X)).unitary Θ x).1ᴴ *
                (((czCycleLayer hm (X := X)).unitary Θ x).1ᴴ * Zk *
                  ((czCycleLayer hm (X := X)).unitary Θ x).1) *
                ((rxLayer hm (param2 m) (X := X)).unitary Θ x).1) *
              ((czCycleLayer hm (X := X)).unitary Θ x).1) *
            ((rxLayer hm (param1 m) (X := X)).unitary Θ x).1) *
          ((encLayer hm enc).unitary Θ x).1 := by
    simp only [U, twoLayerCycleLayers_eq, circuitUnitary_cons, circuitUnitary_nil, one_mul,
      Submonoid.coe_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [hU_expand, hCZ_comm_Zk, hL3.1, hL3_hit]
  change ((encLayer hm enc).unitary Θ x).1ᴴ *
      (((rxLayer hm (param1 m) (X := X)).unitary Θ x).1ᴴ *
        (((czCycleLayer hm (X := X)).unitary Θ x).1ᴴ * A3 *
          ((czCycleLayer hm (X := X)).unitary Θ x).1) *
        ((rxLayer hm (param1 m) (X := X)).unitary Θ x).1) *
      ((encLayer hm enc).unitary Θ x).1 = _
  rw [hL2.1, hL2_hit, hL1.1, hL1_hit]
  change ((encLayer hm enc).unitary Θ x).1ᴴ * A1 * ((encLayer hm enc).unitary Θ x).1 = _
  rw [hL0.1, hL0_hit]
  simp only [A1, A3, Vk, twoLayerLightConeUnitary_eq, rx2k, czPair, rx1Triple, encTriple, kp, kn,
    Submonoid.coe_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-! ### Lemma 3 (`lem:phi-psi`): Auxiliary single-qubit overlap identities -/

/-- Single-qubit state `|(θ, x)⟩ = R_X(θ) R_Y(x) |0⟩` on `EuclideanSpace ℂ Bool` (Lemma 3). -/
noncomputable def ketThetaX (θ x : ℝ) : EuclideanSpace ℂ Bool :=
  WithLp.toLp 2 fun b =>
    if b then
      (Real.cos (θ / 2) * Real.sin (x / 2) : ℝ) - Complex.I * (Real.sin (θ / 2) * Real.cos (x / 2))
    else
      (Real.cos (θ / 2) * Real.cos (x / 2) : ℝ) - Complex.I * (Real.sin (θ / 2) * Real.sin (x / 2))

/-- Check that `ketThetaX θ x` matches `R_X(θ) R_Y(x) |0⟩` from `eq:theta,x` (`main.tex` L885). -/
theorem ketThetaX_eq_rotX_rotY (θ x : ℝ) (b : Bool) :
    (ketThetaX θ x).ofLp b =
      ((rotXGate θ).1 * (rotYGate x).1) (fun _ => b) (fun _ => false) := by
  rw [Matrix.mul_apply]
  let eqv : (Fin 1 → Bool) ≃ Bool := Equiv.funUnique (Fin 1) Bool
  rw [Fintype.sum_equiv eqv _ (fun c =>
      (rotXGate θ).1 (fun _ => b) (fun _ => c) * (rotYGate x).1 (fun _ => c) (fun _ => false))
    (fun z => by
      have hz : z = fun _ : Fin 1 => eqv z := funext fun i => by rw [Fin.eq_zero i]; rfl
      conv_lhs => rw [hz])]
  rw [Fintype.sum_bool]
  simp only [rotXGate_apply, rotYGate_apply, ketThetaX]
  cases b <;> simp <;> ring

/-- Single-qubit state `|(θ, b, s)⟩ = cos(θ/2) |b⟩ + i (-1)^s sin(θ/2) |¬b⟩` (Lemma 3). -/
noncomputable def ketThetaBS (θ : ℝ) (b : Bool) (s : ℕ) : EuclideanSpace ℂ Bool :=
  ((Real.cos (θ / 2) : ℝ) : ℂ) • Cslib.Quantum.ket b +
    (Complex.I * ((-1 : ℂ) ^ s) * (Real.sin (θ / 2) : ℂ)) • Cslib.Quantum.ket (!b)

theorem norm_sq_ketThetaX_sum (θ x : ℝ) :
    ∑ b : Bool, ‖⟪Cslib.Quantum.ket b, ketThetaX θ x⟫_ℂ‖ ^ 2 = 1 := by
  rw [Fintype.sum_bool]
  have h0 : ⟪Cslib.Quantum.ket false, ketThetaX θ x⟫_ℂ = (ketThetaX θ x).ofLp false := by
    rw [PiLp.inner_apply, Fintype.sum_bool]
    simp [Cslib.Quantum.ket_apply]
  have h1 : ⟪Cslib.Quantum.ket true, ketThetaX θ x⟫_ℂ = (ketThetaX θ x).ofLp true := by
    rw [PiLp.inner_apply, Fintype.sum_bool]
    simp [Cslib.Quantum.ket_apply]
  rw [h0, h1, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [ketThetaX, Bool.false_eq_true, ↓reduceIte, Complex.sub_re, Complex.ofReal_re,
    Complex.mul_re, Complex.I_re, zero_mul, mul_zero, sub_zero, Complex.I_im, one_mul, zero_sub,
    Complex.sub_im, Complex.ofReal_im, Complex.mul_im, add_zero, zero_add]
  have hcx := Real.cos_sq_add_sin_sq (x / 2)
  have hct := Real.cos_sq_add_sin_sq (θ / 2)
  calc
    (Real.cos (θ / 2) * Real.sin (x / 2)) * (Real.cos (θ / 2) * Real.sin (x / 2)) +
        -(Real.sin (θ / 2) * Real.cos (x / 2)) * -(Real.sin (θ / 2) * Real.cos (x / 2)) +
      ((Real.cos (θ / 2) * Real.cos (x / 2)) * (Real.cos (θ / 2) * Real.cos (x / 2)) +
        -(Real.sin (θ / 2) * Real.sin (x / 2)) * -(Real.sin (θ / 2) * Real.sin (x / 2)))
      = (Real.cos (θ / 2) ^ 2 + Real.sin (θ / 2) ^ 2) *
          (Real.cos (x / 2) ^ 2 + Real.sin (x / 2) ^ 2) := by ring
    _ = 1 := by rw [hct, hcx]; norm_num

/-- **Lemma 3(i) (`lem:phi-psi`)**:
`∑_{b ∈ {0, 1}} (-1)^b |⟨b | (θ, x)⟩|² = cos(θ) cos(x)`. -/
theorem lemma_phi_psi_part1 (θ x : ℝ) :
    ∑ b : Bool, (if b then (-1 : ℝ) else 1) * ‖⟪Cslib.Quantum.ket b, ketThetaX θ x⟫_ℂ‖ ^ 2 =
      Real.cos θ * Real.cos x := by
  rw [Fintype.sum_bool]
  have h0 : ⟪Cslib.Quantum.ket false, ketThetaX θ x⟫_ℂ = (ketThetaX θ x).ofLp false := by
    rw [PiLp.inner_apply, Fintype.sum_bool]
    simp [Cslib.Quantum.ket_apply]
  have h1 : ⟪Cslib.Quantum.ket true, ketThetaX θ x⟫_ℂ = (ketThetaX θ x).ofLp true := by
    rw [PiLp.inner_apply, Fintype.sum_bool]
    simp [Cslib.Quantum.ket_apply]
  rw [h0, h1, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [ketThetaX, ↓reduceIte, Bool.false_eq_true, Complex.sub_re, Complex.ofReal_re,
    Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im, one_mul, zero_sub, sub_neg_eq_add,
    Complex.sub_im, Complex.ofReal_im, Complex.mul_im, add_zero, zero_add]
  have hct : Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by
    simpa only [mul_div_cancel₀ θ (by norm_num : (2 : ℝ) ≠ 0)] using Real.cos_two_mul' (θ / 2)
  have hcx : Real.cos x = Real.cos (x / 2) ^ 2 - Real.sin (x / 2) ^ 2 := by
    simpa only [mul_div_cancel₀ x (by norm_num : (2 : ℝ) ≠ 0)] using Real.cos_two_mul' (x / 2)
  rw [hct, hcx]
  ring

/-- **Lemma 3(ii) (`lem:phi-psi`)**:
`∑_{b ∈ {0, 1}} (-1)^b |⟨(θ, b, s) | (θ', x)⟩|² = cos(x) (cos(θ) cos(θ') - (-1)^s sin(θ) sin(θ'))`.
-/
theorem lemma_phi_psi_part2 (θ θ' x : ℝ) (s : ℕ) :
    ∑ b : Bool, (if b then (-1 : ℝ) else 1) * ‖⟪ketThetaBS θ b s, ketThetaX θ' x⟫_ℂ‖ ^ 2 =
      Real.cos x * (Real.cos θ * Real.cos θ' - ((-1 : ℝ) ^ s) * Real.sin θ * Real.sin θ') := by
  rw [Fintype.sum_bool]
  have hinner (b : Bool) :
      ⟪ketThetaBS θ b s, ketThetaX θ' x⟫_ℂ =
        (Real.cos (θ / 2) : ℂ) * (ketThetaX θ' x).ofLp b -
          Complex.I * ((((-1 : ℝ) ^ s) : ℝ) : ℂ) * (Real.sin (θ / 2) : ℂ) *
            (ketThetaX θ' x).ofLp (!b) := by
    unfold ketThetaBS
    rw [inner_add_left, inner_smul_left, inner_smul_left]
    have hket (c : Bool) : ⟪Cslib.Quantum.ket c, ketThetaX θ' x⟫_ℂ = (ketThetaX θ' x).ofLp c := by
      rw [PiLp.inner_apply, Fintype.sum_bool]
      cases c <;> simp [Cslib.Quantum.ket_apply]
    rw [hket b, hket (!b)]
    simp only [map_mul, Complex.conj_I, map_pow, map_neg, map_one,
      Complex.conj_ofReal, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one]
    ring
  rw [hinner false, hinner true, Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply]
  simp only [ketThetaX, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, Complex.sub_im, Complex.mul_im, zero_mul, one_mul, mul_zero, sub_zero,
    zero_sub, add_zero, zero_add]
  have hct : Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by
    simpa only [mul_div_cancel₀ θ (by norm_num : (2 : ℝ) ≠ 0)] using Real.cos_two_mul' (θ / 2)
  have hct' : Real.cos θ' = Real.cos (θ' / 2) ^ 2 - Real.sin (θ' / 2) ^ 2 := by
    simpa only [mul_div_cancel₀ θ' (by norm_num : (2 : ℝ) ≠ 0)] using Real.cos_two_mul' (θ' / 2)
  have hcx : Real.cos x = Real.cos (x / 2) ^ 2 - Real.sin (x / 2) ^ 2 := by
    simpa only [mul_div_cancel₀ x (by norm_num : (2 : ℝ) ≠ 0)] using Real.cos_two_mul' (x / 2)
  have hst : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    simpa only [mul_div_cancel₀ θ (by norm_num : (2 : ℝ) ≠ 0)] using Real.sin_two_mul (θ / 2)
  have hst' : Real.sin θ' = 2 * Real.sin (θ' / 2) * Real.cos (θ' / 2) := by
    simpa only [mul_div_cancel₀ θ' (by norm_num : (2 : ℝ) ≠ 0)] using Real.sin_two_mul (θ' / 2)
  rw [hct, hct', hcx, hst, hst']
  rcases Nat.even_or_odd s with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · have h1 : (-1 : ℝ) ^ (r + r) = 1 := by rw [← two_mul, pow_mul]; norm_num
    rw [h1]
    ring
  · have h1 : (-1 : ℝ) ^ (2 * r + 1) = -1 := by rw [pow_add, pow_mul]; norm_num
    rw [h1]
    ring

/-! ### Lemma 2 (`lem:compute-fk`): Exact formula for `f_k(Θ, x)` -/

/-- Action of a placed single-qubit gate `U` on qubit `q` applied to a vector `v`. -/
private theorem place_singleWire_mulVec {m : ℕ} (q : Fin m) (U : Cslib.Quantum.Gate 1)
    (v : (Fin m → Bool) → ℂ) (y : Fin m → Bool) :
    ((Cslib.Quantum.place (singleWire q) U).1 *ᵥ v) y =
      ∑ b : Bool, U.1 (fun _ => y q) (fun _ => b) * v (Function.update y q b) := by
  rw [Matrix.mulVec, dotProduct]
  have hsum :
      ∑ z : Fin m → Bool, (Cslib.Quantum.place (singleWire q) U).1 y z * v z =
        ∑ z ∈ Finset.univ.filter (fun z : Fin m → Bool => ∀ j, j ≠ q → y j = z j),
          U.1 (fun _ => y q) (fun _ => z q) * v z := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Cslib.Quantum.place_apply]
    have hiff : (∀ j, (¬∃ i, singleWire q i = j) → y j = z j) ↔ ∀ j, j ≠ q → y j = z j := by
      simp [singleWire_apply, eq_comm]
    rw [if_congr hiff rfl rfl]
    split_ifs with h
    · simp only [Function.comp_def, singleWire_apply]
    · simp
  rw [hsum]
  refine Finset.sum_nbij' (fun z => z q) (fun b => Function.update y q b) ?_ ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro b _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro j hj
    simp [Function.update_of_ne hj]
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    funext j
    by_cases h : j = q
    · subst h; simp
    · simp [Function.update_of_ne h, (hz j h).symm]
  · intro b _; simp
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    have hupd : Function.update y q (z q) = z := by
      funext j
      by_cases h : j = q
      · subst h; simp
      · simp [Function.update_of_ne h, (hz j h).symm]
    rw [hupd]

/-- **Lemma 2 (`lem:compute-fk`, Appendix A)**:
For the `L = 2` cycle circuit on `m ≥ 3` qubits, the `k`-th local observable expectation value is
`f_k(Θ, x) = cos(x̂_k) cos(θ_{m+k}) cos(θ_k) - cos(x̂_{k-1}) cos(x̂_k) cos(x̂_{k+1}) cos(θ_{k-1}) *
cos(θ_{k+1}) sin(θ_k) sin(θ_{m+k})`. -/
theorem lemma_compute_fk {m : ℕ} (hm : 3 ≤ m) {X : Type*} (enc : X → Fin m → ℝ)
    (k : Fin m) (Θ : EuclideanSpace ℝ (Fin (2 * m))) (x : X) :
    (twoLayerCyclePQC m hm enc).localModelFn k Θ x =
      Real.cos (enc x k) * Real.cos (Θ.ofLp (param2 m k)) * Real.cos (Θ.ofLp (param1 m k)) -
        Real.cos (enc x (cycPrev hm k)) * Real.cos (enc x k) * Real.cos (enc x (cycNext hm k)) *
          Real.cos (Θ.ofLp (param1 m (cycPrev hm k))) *
          Real.cos (Θ.ofLp (param1 m (cycNext hm k))) *
          Real.sin (Θ.ofLp (param1 m k)) * Real.sin (Θ.ofLp (param2 m k)) := by
  let kp := cycPrev hm k
  let kn := cycNext hm k
  let Vk := twoLayerLightConeUnitary hm enc k Θ x
  let Zk := (Cslib.Quantum.place (singleWire k) Cslib.Quantum.Gate.pauliZ).1
  have hkp_ne_k : kp ≠ k := cycPrev_ne_self hm k
  have hkn_ne_k : kn ≠ k := cycNext_ne_self hm k
  have hkp_ne_kn : kp ≠ kn := cycPrev_ne_cycNext hm k
  -- Reduce to `⟨0⋯0| Vk† Z_k Vk |0⋯0⟩` via `eq:Ex-Geom-Local`.
  have hred : (twoLayerCyclePQC m hm enc).localModelFn k Θ x = obsExpectation Vk Zk := by
    rw [GeometricallyLocalPQC.localModelFn_eq, twoLayerCyclePQC_layers, twoLayerCyclePQC_obs,
      obsExpectation_eq_conj, obsExpectation_eq_conj]
    rw [twoLayerCycle_lightCone_reduction hm enc k Θ x]
  rw [hred]
  -- Expand `obsExpectation Vk Zk = ∑ b, (-1)^{b k} ‖(Vk |0⋯0⟩)_b‖²`.
  let ψ : (Fin m → Bool) → ℂ := Vk.1 *ᵥ (zeroKet m).ofLp
  have hexp : obsExpectation Vk Zk =
      ∑ b : Fin m → Bool, (if b k then (-1 : ℝ) else 1) * ‖ψ b‖ ^ 2 := by
    rw [obsExpectation_eq_inner, PiLp.inner_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [Matrix.ofLp_toEuclideanCLM]
    have hZapply : (Zk *ᵥ ψ) b = (if b k then (-1 : ℂ) else 1) * ψ b := by
      rw [Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_single b]
      · simp only [Zk, place_pauliZ_apply, ↓reduceIte]
      · intro c _ hcb
        simp only [Zk, place_pauliZ_apply, hcb.symm, ↓reduceIte, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    change (⟪ψ b, (Zk *ᵥ ψ) b⟫_ℂ).re = _
    rw [hZapply, RCLike.inner_apply, Complex.sq_norm]
    cases b k
    · simp only [Bool.false_eq_true, ↓reduceIte, one_mul, Complex.mul_conj',
        ← Complex.ofReal_pow, Complex.ofReal_re, Complex.sq_norm]
    · simp only [↓reduceIte, neg_mul, one_mul, Complex.mul_conj', Complex.neg_re,
        ← Complex.ofReal_pow, Complex.ofReal_re, Complex.sq_norm]
  rw [hexp]
  -- Compute the amplitude `ψ b = (Vk |0⋯0⟩)_b` explicitly for every basis string `b`.
  let u0 (b : Fin m → Bool) : ℂ :=
    if ∀ q, q ≠ kp → q ≠ k → q ≠ kn → b q = false then
      (ketThetaX (Θ.ofLp (param1 m kp)) (enc x kp)).ofLp (b kp) *
      (ketThetaX (Θ.ofLp (param1 m k)) (enc x k)).ofLp (b k) *
      (ketThetaX (Θ.ofLp (param1 m kn)) (enc x kn)).ofLp (b kn)
    else 0
  have hstage1 :
      ((Cslib.Quantum.place (singleWire kn) (rotXGate (Θ.ofLp (param1 m kn))) *
        Cslib.Quantum.place (singleWire k) (rotXGate (Θ.ofLp (param1 m k))) *
        Cslib.Quantum.place (singleWire kp) (rotXGate (Θ.ofLp (param1 m kp))) *
        Cslib.Quantum.place (singleWire kn) (rotYGate (enc x kn)) *
        Cslib.Quantum.place (singleWire k) (rotYGate (enc x k)) *
        Cslib.Quantum.place (singleWire kp) (rotYGate (enc x kp))).1 *ᵥ (zeroKet m).ofLp) = u0 := by
    have hreord :
        Cslib.Quantum.place (singleWire kn) (rotXGate (Θ.ofLp (param1 m kn))) *
          Cslib.Quantum.place (singleWire k) (rotXGate (Θ.ofLp (param1 m k))) *
          Cslib.Quantum.place (singleWire kp) (rotXGate (Θ.ofLp (param1 m kp))) *
          Cslib.Quantum.place (singleWire kn) (rotYGate (enc x kn)) *
          Cslib.Quantum.place (singleWire k) (rotYGate (enc x k)) *
          Cslib.Quantum.place (singleWire kp) (rotYGate (enc x kp)) =
        Cslib.Quantum.place (singleWire kn)
            (rotXGate (Θ.ofLp (param1 m kn)) * rotYGate (enc x kn)) *
          Cslib.Quantum.place (singleWire k)
            (rotXGate (Θ.ofLp (param1 m k)) * rotYGate (enc x k)) *
          Cslib.Quantum.place (singleWire kp)
            (rotXGate (Θ.ofLp (param1 m kp)) * rotYGate (enc x kp)) := by
      have c1 := singleGate_commute (k₁ := kp) (k₂ := kn)
        (rotXGate (Θ.ofLp (param1 m kp))) (rotYGate (enc x kn)) (fun h => absurd h hkp_ne_kn)
      have c2 := singleGate_commute (k₁ := k) (k₂ := kn)
        (rotXGate (Θ.ofLp (param1 m k))) (rotYGate (enc x kn)) (fun h => absurd h.symm hkn_ne_k)
      have c3 := singleGate_commute (k₁ := kp) (k₂ := k)
        (rotXGate (Θ.ofLp (param1 m kp))) (rotYGate (enc x k)) (fun h => absurd h hkp_ne_k)
      rw [map_mul, map_mul, map_mul]
      calc
        _ = Cslib.Quantum.place (singleWire kn) (rotXGate (Θ.ofLp (param1 m kn))) *
              Cslib.Quantum.place (singleWire k) (rotXGate (Θ.ofLp (param1 m k))) *
              (Cslib.Quantum.place (singleWire kp) (rotXGate (Θ.ofLp (param1 m kp))) *
                Cslib.Quantum.place (singleWire kn) (rotYGate (enc x kn))) *
              Cslib.Quantum.place (singleWire k) (rotYGate (enc x k)) *
              Cslib.Quantum.place (singleWire kp) (rotYGate (enc x kp)) := by simp only [mul_assoc]
        _ = Cslib.Quantum.place (singleWire kn) (rotXGate (Θ.ofLp (param1 m kn))) *
              (Cslib.Quantum.place (singleWire k) (rotXGate (Θ.ofLp (param1 m k))) *
                Cslib.Quantum.place (singleWire kn) (rotYGate (enc x kn))) *
              Cslib.Quantum.place (singleWire kp) (rotXGate (Θ.ofLp (param1 m kp))) *
              Cslib.Quantum.place (singleWire k) (rotYGate (enc x k)) *
              Cslib.Quantum.place (singleWire kp) (rotYGate (enc x kp)) := by
            rw [c1]; simp only [mul_assoc]
        _ = Cslib.Quantum.place (singleWire kn) (rotXGate (Θ.ofLp (param1 m kn))) *
              Cslib.Quantum.place (singleWire kn) (rotYGate (enc x kn)) *
              Cslib.Quantum.place (singleWire k) (rotXGate (Θ.ofLp (param1 m k))) *
              (Cslib.Quantum.place (singleWire kp) (rotXGate (Θ.ofLp (param1 m kp))) *
                Cslib.Quantum.place (singleWire k) (rotYGate (enc x k))) *
              Cslib.Quantum.place (singleWire kp) (rotYGate (enc x kp)) := by
            rw [c2]; simp only [mul_assoc]
        _ = _ := by rw [c3]; simp only [mul_assoc]
    rw [hreord]
    funext b
    simp only [Submonoid.coe_mul, ← Matrix.mulVec_mulVec]
    rw [place_singleWire_mulVec, Fintype.sum_bool]
    simp_rw [place_singleWire_mulVec, Fintype.sum_bool, zeroKet_ofLp]
    have hupd_eq (bn bk bp : Bool) :
        (Function.update (Function.update (Function.update b kn bn) k bk) kp bp =
          fun _ => false) ↔
        (bn = false ∧ bk = false ∧ bp = false ∧ ∀ q, q ≠ kp → q ≠ k → q ≠ kn → b q = false) := by
      constructor
      · intro h
        have h1 := congrFun h kp
        have h2 := congrFun h k
        have h3 := congrFun h kn
        simp only [Function.update_self, Function.update_of_ne hkp_ne_k.symm,
          Function.update_of_ne hkp_ne_kn.symm, Function.update_of_ne hkn_ne_k] at h1 h2 h3
        refine ⟨h3, h2, h1, fun q hq1 hq2 hq3 => ?_⟩
        have hq := congrFun h q
        simpa only [Function.update_of_ne hq1, Function.update_of_ne hq2,
          Function.update_of_ne hq3] using hq
      · rintro ⟨rfl, rfl, rfl, hall⟩
        funext q
        by_cases h1 : q = kp
        · subst h1; simp
        · by_cases h2 : q = k
          · subst h2; simp [h1]
          · by_cases h3 : q = kn
            · subst h3; simp [h1, h2]
            · simp [h1, h2, h3, hall q h1 h2 h3]
    simp only [hupd_eq, Bool.true_eq_false, false_and, ↓reduceIte, mul_zero, add_zero, zero_add,
      true_and]
    by_cases hall : ∀ q, q ≠ kp → q ≠ k → q ≠ kn → b q = false
    · simp only [u0, iff_true_intro hall, ↓reduceIte, mul_one, Function.update_of_ne hkn_ne_k.symm,
        Function.update_of_ne hkp_ne_kn, Function.update_of_ne hkp_ne_k,
        Submonoid.coe_mul, ← ketThetaX_eq_rotX_rotY]
      ring
    · simp only [u0, iff_false_intro hall, ↓reduceIte, mul_zero]
  -- Apply `R_{X_k}(θ_{m+k}) * CZ_{k, kn} * CZ_{kp, k}` to `u0`.
  have hψ_eq (b : Fin m → Bool) :
      ψ b =
        if ∀ q, q ≠ kp → q ≠ k → q ≠ kn → b q = false then
          let s : ℕ := (if b kp then 1 else 0) + (if b kn then 1 else 0)
          (((-1 : ℂ) ^ ((if b k then 1 else 0) * s)) *
            ⟪ketThetaBS (Θ.ofLp (param2 m k)) (b k) s,
              ketThetaX (Θ.ofLp (param1 m k)) (enc x k)⟫_ℂ) *
            (ketThetaX (Θ.ofLp (param1 m kp)) (enc x kp)).ofLp (b kp) *
            (ketThetaX (Θ.ofLp (param1 m kn)) (enc x kn)).ofLp (b kn)
        else 0 := by
    have hVk_split :
        ψ = (Cslib.Quantum.place (singleWire k) (rotXGate (Θ.ofLp (param2 m k)))).1 *ᵥ
          ((Cslib.Quantum.place (pairWire (cycNext_ne_self hm k).symm) czGate).1 *ᵥ
            ((Cslib.Quantum.place (pairWire (cycNext_ne_self hm kp).symm) czGate).1 *ᵥ u0)) := by
      simp only [ψ, ← hstage1, Vk, twoLayerLightConeUnitary_eq, kp, kn, Submonoid.coe_mul,
        Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [hVk_split, place_singleWire_mulVec, Fintype.sum_bool]
    have hcz_apply (u v : Fin m) (huv : u ≠ v) (w : (Fin m → Bool) → ℂ) (z : Fin m → Bool) :
        ((Cslib.Quantum.place (pairWire huv) czGate).1 *ᵥ w) z =
          (if z u && z v then (-1 : ℂ) else 1) * w z := by
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single z]
      · rw [place_czGate_apply]; simp
      · intro c _ hcz
        rw [place_czGate_apply]
        simp [hcz.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hcz_apply]
    have hkp_next : cycNext hm kp = k := cycNext_cycPrev hm k
    have hupd_off (c : Bool) :
        (∀ q, q ≠ kp → q ≠ k → q ≠ kn → Function.update b k c q = false) ↔
          (∀ q, q ≠ kp → q ≠ k → q ≠ kn → b q = false) := by
      refine forall_congr' fun q => forall_congr' fun _ => forall_congr' fun hqk =>
        forall_congr' fun _ => ?_
      rw [Function.update_of_ne hqk]
    by_cases hall : ∀ q, q ≠ kp → q ≠ k → q ≠ kn → b q = false
    · simp only [u0, hupd_off, iff_true_intro hall, ↓reduceIte, Function.update_self,
        Function.update_of_ne hkp_ne_k, Function.update_of_ne hkn_ne_k,
        Function.update_of_ne (cycNext_ne_self hm k), hkp_next, rotXGate_apply]
      have hinner_val (bk : Bool) (s : ℕ) :
          ⟪ketThetaBS (Θ.ofLp (param2 m k)) bk s, ketThetaX (Θ.ofLp (param1 m k)) (enc x k)⟫_ℂ =
            (Real.cos (Θ.ofLp (param2 m k) / 2) : ℂ) *
                (ketThetaX (Θ.ofLp (param1 m k)) (enc x k)).ofLp bk -
              Complex.I * ((-1 : ℂ) ^ s) * (Real.sin (Θ.ofLp (param2 m k) / 2) : ℂ) *
                (ketThetaX (Θ.ofLp (param1 m k)) (enc x k)).ofLp (!bk) := by
        unfold ketThetaBS
        rw [inner_add_left, inner_smul_left, inner_smul_left]
        have hket (c : Bool) :
            ⟪Cslib.Quantum.ket c, ketThetaX (Θ.ofLp (param1 m k)) (enc x k)⟫_ℂ =
              (ketThetaX (Θ.ofLp (param1 m k)) (enc x k)).ofLp c := by
          rw [PiLp.inner_apply, Fintype.sum_bool]
          cases c <;> simp [Cslib.Quantum.ket_apply]
        rw [hket bk, hket (!bk)]
        simp only [map_mul, Complex.conj_I, map_pow, map_neg, map_one, Complex.conj_ofReal]
        ring
      rw [hinner_val]
      change _ = _
      have hkn_eq : cycNext hm k = kn := rfl
      rw [hkn_eq]
      cases b k <;> cases b kp <;> cases b kn <;> simp <;> ring
    · simp only [u0, hupd_off, iff_false_intro hall, ↓reduceIte, mul_zero, add_zero]
  -- Sum over the 3 qubits `{kp, k, kn}`.
  let embed3 : Bool × Bool × Bool → (Fin m → Bool) :=
    fun t q => if q = kp then t.1 else if q = k then t.2.1 else if q = kn then t.2.2 else false
  have hsum_restrict :
      ∑ b : Fin m → Bool, (if b k then (-1 : ℝ) else 1) * ‖ψ b‖ ^ 2 =
        ∑ b ∈ Finset.univ.filter
          (fun b : Fin m → Bool => ∀ q, q ≠ kp → q ≠ k → q ≠ kn → b q = false),
          (if b k then (-1 : ℝ) else 1) * ‖ψ b‖ ^ 2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases h : ∀ q, q ≠ kp → q ≠ k → q ≠ kn → b q = false
    · simp only [iff_true_intro h, ↓reduceIte]
    · simp only [iff_false_intro h, ↓reduceIte, hψ_eq b, norm_zero, zero_pow (by norm_num : 2 ≠ 0),
        mul_zero]
  rw [hsum_restrict]
  have hbij :
      ∑ b ∈ Finset.univ.filter
        (fun b : Fin m → Bool => ∀ q, q ≠ kp → q ≠ k → q ≠ kn → b q = false),
          (if b k then (-1 : ℝ) else 1) * ‖ψ b‖ ^ 2 =
        ∑ t : Bool × Bool × Bool,
          (if t.2.1 then (-1 : ℝ) else 1) *
            ‖⟪ketThetaBS (Θ.ofLp (param2 m k)) t.2.1
                ((if t.1 then 1 else 0) + (if t.2.2 then 1 else 0)),
              ketThetaX (Θ.ofLp (param1 m k)) (enc x k)⟫_ℂ‖ ^ 2 *
            ‖⟪Cslib.Quantum.ket t.1, ketThetaX (Θ.ofLp (param1 m kp)) (enc x kp)⟫_ℂ‖ ^ 2 *
            ‖⟪Cslib.Quantum.ket t.2.2, ketThetaX (Θ.ofLp (param1 m kn)) (enc x kn)⟫_ℂ‖ ^ 2 := by
    refine Finset.sum_nbij' (fun b => (b kp, b k, b kn)) embed3 ?_ ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro t _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, embed3]
      intro q h1 h2 h3
      simp [h1, h2, h3]
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      funext q
      by_cases h1 : q = kp
      · subst h1; simp [embed3]
      · by_cases h2 : q = k
        · subst h2; simp [embed3, h1]
        · by_cases h3 : q = kn
          · subst h3; simp [embed3, h1, h2]
          · simp [embed3, h1, h2, h3, hb q h1 h2 h3]
    · intro ⟨bp, bk, bn⟩ _
      simp [embed3, hkp_ne_k.symm, hkp_ne_kn.symm, hkn_ne_k]
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      rw [hψ_eq b]
      simp only [iff_true_intro hb, ↓reduceIte, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
        one_mul, mul_pow]
      have hket (θ_val x_val : ℝ) (c : Bool) :
          ‖(ketThetaX θ_val x_val).ofLp c‖ = ‖⟪Cslib.Quantum.ket c, ketThetaX θ_val x_val⟫_ℂ‖ := by
        congr 1
        rw [PiLp.inner_apply, Fintype.sum_bool]
        cases c <;> simp [Cslib.Quantum.ket_apply]
      rw [hket _ _ (b kp), hket _ _ (b kn)]
      ring
  rw [hbij, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  -- Swap `bk` to the innermost sum and apply Lemma 3(ii), then Lemma 3(i) + normalization.
  have hinner_k (bp bn : Bool) :
      ∑ bk : Bool, (if bk then (-1 : ℝ) else 1) *
          ‖⟪ketThetaBS (Θ.ofLp (param2 m k)) bk ((if bp then 1 else 0) + (if bn then 1 else 0)),
            ketThetaX (Θ.ofLp (param1 m k)) (enc x k)⟫_ℂ‖ ^ 2 *
          ‖⟪Cslib.Quantum.ket bp, ketThetaX (Θ.ofLp (param1 m kp)) (enc x kp)⟫_ℂ‖ ^ 2 *
          ‖⟪Cslib.Quantum.ket bn, ketThetaX (Θ.ofLp (param1 m kn)) (enc x kn)⟫_ℂ‖ ^ 2 =
        ‖⟪Cslib.Quantum.ket bp, ketThetaX (Θ.ofLp (param1 m kp)) (enc x kp)⟫_ℂ‖ ^ 2 *
          ‖⟪Cslib.Quantum.ket bn, ketThetaX (Θ.ofLp (param1 m kn)) (enc x kn)⟫_ℂ‖ ^ 2 *
          (Real.cos (enc x k) *
            (Real.cos (Θ.ofLp (param2 m k)) * Real.cos (Θ.ofLp (param1 m k)) -
              ((-1 : ℝ) ^ ((if bp then 1 else 0) + (if bn then 1 else 0))) *
                Real.sin (Θ.ofLp (param2 m k)) * Real.sin (Θ.ofLp (param1 m k)))) := by
    have hpull :
        ∑ bk : Bool, (if bk then (-1 : ℝ) else 1) *
            ‖⟪ketThetaBS (Θ.ofLp (param2 m k)) bk ((if bp then 1 else 0) + (if bn then 1 else 0)),
              ketThetaX (Θ.ofLp (param1 m k)) (enc x k)⟫_ℂ‖ ^ 2 *
            ‖⟪Cslib.Quantum.ket bp, ketThetaX (Θ.ofLp (param1 m kp)) (enc x kp)⟫_ℂ‖ ^ 2 *
            ‖⟪Cslib.Quantum.ket bn, ketThetaX (Θ.ofLp (param1 m kn)) (enc x kn)⟫_ℂ‖ ^ 2 =
          ‖⟪Cslib.Quantum.ket bp, ketThetaX (Θ.ofLp (param1 m kp)) (enc x kp)⟫_ℂ‖ ^ 2 *
            ‖⟪Cslib.Quantum.ket bn, ketThetaX (Θ.ofLp (param1 m kn)) (enc x kn)⟫_ℂ‖ ^ 2 *
            ∑ bk : Bool, (if bk then (-1 : ℝ) else 1) *
              ‖⟪ketThetaBS (Θ.ofLp (param2 m k)) bk ((if bp then 1 else 0) + (if bn then 1 else 0)),
                ketThetaX (Θ.ofLp (param1 m k)) (enc x k)⟫_ℂ‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun bk _ => by ring
    rw [hpull, lemma_phi_psi_part2]
  have hswap :
      ∑ bp : Bool, ∑ bk : Bool, ∑ bn : Bool,
          (if bk then (-1 : ℝ) else 1) *
            ‖⟪ketThetaBS (Θ.ofLp (param2 m k)) bk ((if bp then 1 else 0) + (if bn then 1 else 0)),
              ketThetaX (Θ.ofLp (param1 m k)) (enc x k)⟫_ℂ‖ ^ 2 *
            ‖⟪Cslib.Quantum.ket bp, ketThetaX (Θ.ofLp (param1 m kp)) (enc x kp)⟫_ℂ‖ ^ 2 *
            ‖⟪Cslib.Quantum.ket bn, ketThetaX (Θ.ofLp (param1 m kn)) (enc x kn)⟫_ℂ‖ ^ 2 =
        ∑ bp : Bool, ∑ bn : Bool,
          ‖⟪Cslib.Quantum.ket bp, ketThetaX (Θ.ofLp (param1 m kp)) (enc x kp)⟫_ℂ‖ ^ 2 *
            ‖⟪Cslib.Quantum.ket bn, ketThetaX (Θ.ofLp (param1 m kn)) (enc x kn)⟫_ℂ‖ ^ 2 *
            (Real.cos (enc x k) *
              (Real.cos (Θ.ofLp (param2 m k)) * Real.cos (Θ.ofLp (param1 m k)) -
                ((-1 : ℝ) ^ ((if bp then 1 else 0) + (if bn then 1 else 0))) *
                  Real.sin (Θ.ofLp (param2 m k)) * Real.sin (Θ.ofLp (param1 m k)))) := by
    refine Finset.sum_congr rfl fun bp _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun bn _ => hinner_k bp bn
  rw [hswap]
  have hsign (b : Bool) : ((-1 : ℝ) ^ (if b then 1 else 0)) = if b then (-1 : ℝ) else 1 := by
    cases b <;> norm_num
  have hterm1 :
      ∑ bp : Bool, ∑ bn : Bool,
          ‖⟪Cslib.Quantum.ket bp, ketThetaX (Θ.ofLp (param1 m kp)) (enc x kp)⟫_ℂ‖ ^ 2 *
            ‖⟪Cslib.Quantum.ket bn, ketThetaX (Θ.ofLp (param1 m kn)) (enc x kn)⟫_ℂ‖ ^ 2 = 1 := by
    simp_rw [← Finset.mul_sum, norm_sq_ketThetaX_sum, mul_one, norm_sq_ketThetaX_sum]
  have hterm2 :
      ∑ bp : Bool, ∑ bn : Bool,
          ‖⟪Cslib.Quantum.ket bp, ketThetaX (Θ.ofLp (param1 m kp)) (enc x kp)⟫_ℂ‖ ^ 2 *
            ‖⟪Cslib.Quantum.ket bn, ketThetaX (Θ.ofLp (param1 m kn)) (enc x kn)⟫_ℂ‖ ^ 2 *
            ((-1 : ℝ) ^ ((if bp then 1 else 0) + (if bn then 1 else 0))) =
        (Real.cos (Θ.ofLp (param1 m kp)) * Real.cos (enc x kp)) *
          (Real.cos (Θ.ofLp (param1 m kn)) * Real.cos (enc x kn)) := by
    calc
      ∑ bp : Bool, ∑ bn : Bool,
          ‖⟪Cslib.Quantum.ket bp, ketThetaX (Θ.ofLp (param1 m kp)) (enc x kp)⟫_ℂ‖ ^ 2 *
            ‖⟪Cslib.Quantum.ket bn, ketThetaX (Θ.ofLp (param1 m kn)) (enc x kn)⟫_ℂ‖ ^ 2 *
            ((-1 : ℝ) ^ ((if bp then 1 else 0) + (if bn then 1 else 0)))
        = (∑ bp : Bool, (if bp then (-1 : ℝ) else 1) *
              ‖⟪Cslib.Quantum.ket bp, ketThetaX (Θ.ofLp (param1 m kp)) (enc x kp)⟫_ℂ‖ ^ 2) *
            (∑ bn : Bool, (if bn then (-1 : ℝ) else 1) *
              ‖⟪Cslib.Quantum.ket bn, ketThetaX (Θ.ofLp (param1 m kn)) (enc x kn)⟫_ℂ‖ ^ 2) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun bp _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun bn _ => ?_
          rw [pow_add, hsign bp, hsign bn]
          ring
      _ = (Real.cos (Θ.ofLp (param1 m kp)) * Real.cos (enc x kp)) *
            (Real.cos (Θ.ofLp (param1 m kn)) * Real.cos (enc x kn)) := by
          rw [lemma_phi_psi_part1, lemma_phi_psi_part1]
  have hsplit_sum :
      ∑ bp : Bool, ∑ bn : Bool,
          ‖⟪Cslib.Quantum.ket bp, ketThetaX (Θ.ofLp (param1 m kp)) (enc x kp)⟫_ℂ‖ ^ 2 *
            ‖⟪Cslib.Quantum.ket bn, ketThetaX (Θ.ofLp (param1 m kn)) (enc x kn)⟫_ℂ‖ ^ 2 *
            (Real.cos (enc x k) *
              (Real.cos (Θ.ofLp (param2 m k)) * Real.cos (Θ.ofLp (param1 m k)) -
                ((-1 : ℝ) ^ ((if bp then 1 else 0) + (if bn then 1 else 0))) *
                  Real.sin (Θ.ofLp (param2 m k)) * Real.sin (Θ.ofLp (param1 m k)))) =
        (∑ bp : Bool, ∑ bn : Bool,
          ‖⟪Cslib.Quantum.ket bp, ketThetaX (Θ.ofLp (param1 m kp)) (enc x kp)⟫_ℂ‖ ^ 2 *
            ‖⟪Cslib.Quantum.ket bn, ketThetaX (Θ.ofLp (param1 m kn)) (enc x kn)⟫_ℂ‖ ^ 2) *
          (Real.cos (enc x k) * Real.cos (Θ.ofLp (param2 m k)) * Real.cos (Θ.ofLp (param1 m k))) -
        (∑ bp : Bool, ∑ bn : Bool,
          ‖⟪Cslib.Quantum.ket bp, ketThetaX (Θ.ofLp (param1 m kp)) (enc x kp)⟫_ℂ‖ ^ 2 *
            ‖⟪Cslib.Quantum.ket bn, ketThetaX (Θ.ofLp (param1 m kn)) (enc x kn)⟫_ℂ‖ ^ 2 *
            ((-1 : ℝ) ^ ((if bp then 1 else 0) + (if bn then 1 else 0)))) *
          (Real.cos (enc x k) * Real.sin (Θ.ofLp (param2 m k)) *
            Real.sin (Θ.ofLp (param1 m k))) := by
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun bp _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun bn _ => by ring
  rw [hsplit_sum, hterm1, hterm2]
  ring

end Papers.arxiv_2202_08232
