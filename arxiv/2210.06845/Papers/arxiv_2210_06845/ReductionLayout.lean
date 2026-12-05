/-
Copyright (c) 2026 The FormalPapers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Ganian, Thekla Hamm, Viktoriia
   Korchemna, Karolina Okrasa, Kirill Simonov, "The Fine-Grained Complexity of Graph
   Homomorphism Parameterized by Clique-Width", arXiv:2210.06845,
   https://arxiv.org/abs/2210.06845, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2022.66. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.PolyTime.CSP.Vars
public import Papers.arxiv_2210_06845.ReductionSetup

import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 5.2 Fixed-Stride Vertex Layout and `qcspToHomExt` (`arXiv:2210.06845`)

This module defines the fixed-stride vertex/edge/precoloring layout, the reduction map
$\varphi \mapsto (G_\varphi, h')$ (`RedSetup.qcspToHomExt`) of Section 5.2
(`main-homocliquewidth.tex:718-766`) of Ganian, Hamm, Korchemna, Okrasa, and Simonov
(`arXiv:2210.06845`), bounded-table mirrors (`actVB`, `actUB`, `iterEdges0B`, `iterPre0B`,
`crossEdgesB`, `buildMainHomExtB`), and precoloring vertex-ID uniqueness.
-/

public section

open Cslib.Complexity Cslib.Logic.PL Function PaperLib PaperLib.Computability
open PaperLib.SimpleGraph Set

namespace Papers.arxiv_2210_06845

namespace RedSetup

section Layout

variable {V : Type} {H : _root_.SimpleGraph V}
  {F : SymmFactorization (ofSimpleGraph H)} {i : Fin F.m} {q : ℕ}
  (S : RedSetup F i q)

/-- Trivial no-instance `(K_2, [0 ↦ v₀, 1 ↦ v₀])` of `HomExtProblem H`. -/
@[expose]
def noInst : HomExtInst V := ⟨⟨[0, 1], [(0, 1)]⟩, [(0, S.v₀), (1, S.v₀)]⟩

theorem noInst_not_mem : S.noInst ∉ HomExtProblem H := by
  rintro ⟨h, hext⟩
  let u₀ : {u // u ∈ S.noInst.graph.vertices} := ⟨0, by simp [noInst]⟩
  let u₁ : {u // u ∈ S.noInst.graph.vertices} := ⟨1, by simp [noInst]⟩
  have h0 : h u₀ = S.v₀ := hext u₀ S.v₀ (by simp [noInst, HomExtInst.partialMap_apply, u₀])
  have h1 : h u₁ = S.v₀ := hext u₁ S.v₀ (by simp [noInst, HomExtInst.partialMap_apply, u₁])
  have hadj : S.noInst.graph.induced.Adj u₀ u₁ := by
    rw [Graph.induced_adj, Graph.toSimpleGraph_adj]
    simp [noInst, u₀, u₁]
  have hh := h.map_adj hadj
  rw [h0, h1] at hh
  exact H.loopless.irrefl S.v₀ hh

/-- Upper cap on `orGad` vertex counts. -/
@[expose]
def maxOr : ℕ := (Finset.univ.sup S.nOr) + 1

/-- Upper cap on `impV` internal vertex counts. -/
@[expose]
def maxIntV : ℕ := (Finset.univ.sup S.nIntV) + 1

/-- Upper cap on `impU` internal vertex counts. -/
@[expose]
def maxIntU : ℕ := (Finset.univ.sup S.nIntU) + 1

/-- Per-triple slot capacity `2 + maxIntV + maxIntU`. -/
@[expose]
def blockCap : ℕ := 2 + S.maxIntV + S.maxIntU

/-- Number of `(s, k, d)` triples per iteration. -/
@[expose]
def numTriples : ℕ := q * S.B ^ q * S.rI

/-- Fixed vertex stride per iteration `j < L`. -/
@[expose]
def stride : ℕ := S.maxOr + S.numTriples * S.blockCap

theorem nOr_lt_maxOr (p : Fin (S.B ^ q + 1)) : S.nOr p < S.maxOr :=
  Nat.lt_succ_of_le (Finset.le_sup (f := S.nOr) (Finset.mem_univ p))

theorem nIntV_lt_maxIntV (d : Fin S.rI) : S.nIntV d < S.maxIntV :=
  Nat.lt_succ_of_le (Finset.le_sup (f := S.nIntV) (Finset.mem_univ d))

theorem nIntU_lt_maxIntU (d : Fin S.rI) : S.nIntU d < S.maxIntU :=
  Nat.lt_succ_of_le (Finset.le_sup (f := S.nIntU) (Finset.mem_univ d))

theorem stride_pos : 0 < S.stride := by
  dsimp [stride, maxOr]; omega

/-- Bijective encoding of `(s : Fin q, k : Fin (B ^ q), d : Fin rI)` into `Fin numTriples`. -/
@[expose]
def tripleIdx (s : Fin q) (k : Fin (S.B ^ q)) (d : Fin S.rI) : Fin S.numTriples :=
  ⟨(s.1 * S.B ^ q + k.1) * S.rI + d.1, by
    have h1 : s.1 * S.B ^ q + k.1 < q * S.B ^ q := by
      calc s.1 * S.B ^ q + k.1 < s.1 * S.B ^ q + S.B ^ q := Nat.add_lt_add_left k.isLt _
        _ = (s.1 + 1) * S.B ^ q := by ring
        _ ≤ q * S.B ^ q := Nat.mul_le_mul_right _ (by omega)
    dsimp [numTriples]
    calc (s.1 * S.B ^ q + k.1) * S.rI + d.1
        < (s.1 * S.B ^ q + k.1) * S.rI + S.rI := Nat.add_lt_add_left d.isLt _
      _ = (s.1 * S.B ^ q + k.1 + 1) * S.rI := by ring
      _ ≤ (q * S.B ^ q) * S.rI := Nat.mul_le_mul_right _ (by omega)⟩

theorem tripleIdx_inj {s₁ s₂ : Fin q} {k₁ k₂ : Fin (S.B ^ q)} {d₁ d₂ : Fin S.rI}
    (h : S.tripleIdx s₁ k₁ d₁ = S.tripleIdx s₂ k₂ d₂) :
    s₁ = s₂ ∧ k₁ = k₂ ∧ d₁ = d₂ := by
  have hv := congrArg Fin.val h
  dsimp [tripleIdx] at hv
  have hrI_pos : 0 < S.rI := by have := S.hrI; omega
  have hBpow_pos : 0 < S.B ^ q := k₁.pos
  have hd : d₁.1 = d₂.1 := by
    have m1 : ((s₁.1 * S.B ^ q + k₁.1) * S.rI + d₁.1) % S.rI = d₁.1 := by
      rw [mul_comm _ S.rI, Nat.mul_add_mod, Nat.mod_eq_of_lt d₁.isLt]
    have m2 : ((s₂.1 * S.B ^ q + k₂.1) * S.rI + d₂.1) % S.rI = d₂.1 := by
      rw [mul_comm _ S.rI, Nat.mul_add_mod, Nat.mod_eq_of_lt d₂.isLt]
    rw [← m1, hv, m2]
  have hsk : s₁.1 * S.B ^ q + k₁.1 = s₂.1 * S.B ^ q + k₂.1 := by
    have q1 : ((s₁.1 * S.B ^ q + k₁.1) * S.rI + d₁.1) / S.rI = s₁.1 * S.B ^ q + k₁.1 := by
      rw [mul_comm _ S.rI, Nat.mul_add_div hrI_pos, Nat.div_eq_of_lt d₁.isLt, add_zero]
    have q2 : ((s₂.1 * S.B ^ q + k₂.1) * S.rI + d₂.1) / S.rI = s₂.1 * S.B ^ q + k₂.1 := by
      rw [mul_comm _ S.rI, Nat.mul_add_div hrI_pos, Nat.div_eq_of_lt d₂.isLt, add_zero]
    rw [← q1, hv, q2]
  have hk : k₁.1 = k₂.1 := by
    have m1 : (s₁.1 * S.B ^ q + k₁.1) % S.B ^ q = k₁.1 := by
      rw [mul_comm s₁.1 _, Nat.mul_add_mod, Nat.mod_eq_of_lt k₁.isLt]
    have m2 : (s₂.1 * S.B ^ q + k₂.1) % S.B ^ q = k₂.1 := by
      rw [mul_comm s₂.1 _, Nat.mul_add_mod, Nat.mod_eq_of_lt k₂.isLt]
    rw [← m1, hsk, m2]
  have hs : s₁.1 = s₂.1 := by
    have q1 : (s₁.1 * S.B ^ q + k₁.1) / S.B ^ q = s₁.1 := by
      rw [mul_comm s₁.1 _, Nat.mul_add_div hBpow_pos, Nat.div_eq_of_lt k₁.isLt, add_zero]
    have q2 : (s₂.1 * S.B ^ q + k₂.1) / S.B ^ q = s₂.1 := by
      rw [mul_comm s₂.1 _, Nat.mul_add_div hBpow_pos, Nat.div_eq_of_lt k₂.isLt, add_zero]
    rw [← q1, hsk, q2]
  exact ⟨Fin.ext hs, Fin.ext hk, Fin.ext hd⟩

/-- Slot offset of `z_V` for triple `t`. -/
@[expose]
def vOff (t : Fin S.numTriples) : ℕ := S.maxOr + t.1 * S.blockCap

/-- Slot offset of `z_U` for triple `t`. -/
@[expose]
def uOff (t : Fin S.numTriples) : ℕ := S.maxOr + t.1 * S.blockCap + 1

/-- Slot offset of internal vertex `u` of `impV` for triple `t`. -/
@[expose]
def intVOff (t : Fin S.numTriples) (u : ℕ) : ℕ := S.maxOr + t.1 * S.blockCap + 2 + u

/-- Slot offset of internal vertex `u` of `impU` for triple `t`. -/
@[expose]
def intUOff (t : Fin S.numTriples) (u : ℕ) : ℕ :=
  S.maxOr + t.1 * S.blockCap + 2 + S.maxIntV + u

theorem block_bounds (t : Fin S.numTriples) :
    t.1 * S.blockCap + S.blockCap ≤ S.numTriples * S.blockCap := by
  calc t.1 * S.blockCap + S.blockCap = (t.1 + 1) * S.blockCap := by ring
    _ ≤ S.numTriples * S.blockCap := Nat.mul_le_mul_right _ (by omega)

theorem vOff_lt_stride (t : Fin S.numTriples) : S.vOff t < S.stride := by
  have := S.block_bounds t; dsimp [vOff, stride, blockCap] at *; omega

theorem uOff_lt_stride (t : Fin S.numTriples) : S.uOff t < S.stride := by
  have := S.block_bounds t; dsimp [uOff, stride, blockCap] at *; omega

theorem intVOff_lt_stride (t : Fin S.numTriples) {u : ℕ} (hu : u < S.maxIntV) :
    S.intVOff t u < S.stride := by
  have := S.block_bounds t; dsimp [intVOff, stride, blockCap] at *; omega

theorem intUOff_lt_stride (t : Fin S.numTriples) {u : ℕ} (hu : u < S.maxIntU) :
    S.intUOff t u < S.stride := by
  have := S.block_bounds t; dsimp [intUOff, stride, blockCap] at *; omega

theorem vOff_inj {t₁ t₂ : Fin S.numTriples} (h : S.vOff t₁ = S.vOff t₂) : t₁ = t₂ := by
  have hbc : 0 < S.blockCap := by dsimp [blockCap]; omega
  dsimp [vOff] at h
  exact Fin.ext (Nat.eq_of_mul_eq_mul_right hbc (by omega))

/-- Inverse of `tripleIdx` decoding `Fin numTriples` into `(Fin q, Fin (B ^ q), Fin rI)`. -/
def decodeTriple (t : Fin S.numTriples) : Fin q × Fin (S.B ^ q) × Fin S.rI :=
  let hrI_pos : 0 < S.rI := by have := S.hrI; omega
  let hBp_pos : 0 < S.B ^ q := Nat.pow_pos (by have := S.hB; omega)
  let d : Fin S.rI := ⟨t.1 % S.rI, Nat.mod_lt _ hrI_pos⟩
  let sk := t.1 / S.rI
  let k : Fin (S.B ^ q) := ⟨sk % S.B ^ q, Nat.mod_lt _ hBp_pos⟩
  let s : Fin q := ⟨sk / S.B ^ q, by
    have ht : t.1 < q * S.B ^ q * S.rI := t.isLt
    have hsk : sk < q * S.B ^ q := (Nat.div_lt_iff_lt_mul hrI_pos).mpr ht
    exact (Nat.div_lt_iff_lt_mul hBp_pos).mpr hsk⟩
  (s, k, d)

@[simp]
theorem decodeTriple_tripleIdx (s : Fin q) (k : Fin (S.B ^ q)) (d : Fin S.rI) :
    S.decodeTriple (S.tripleIdx s k d) = (s, k, d) := by
  have hrI_pos : 0 < S.rI := by have := S.hrI; omega
  have hBp_pos : 0 < S.B ^ q := k.pos
  dsimp only [decodeTriple, tripleIdx]
  have hd : ((s.1 * S.B ^ q + k.1) * S.rI + d.1) % S.rI = d.1 := by
    rw [mul_comm _ S.rI, Nat.mul_add_mod, Nat.mod_eq_of_lt d.isLt]
  have hsk : ((s.1 * S.B ^ q + k.1) * S.rI + d.1) / S.rI = s.1 * S.B ^ q + k.1 := by
    rw [mul_comm _ S.rI, Nat.mul_add_div hrI_pos, Nat.div_eq_of_lt d.isLt, add_zero]
  have hk : (s.1 * S.B ^ q + k.1) % S.B ^ q = k.1 := by
    rw [mul_comm s.1 _, Nat.mul_add_mod, Nat.mod_eq_of_lt k.isLt]
  have hs : (s.1 * S.B ^ q + k.1) / S.B ^ q = s.1 := by
    rw [mul_comm s.1 _, Nat.mul_add_div hBp_pos, Nat.div_eq_of_lt k.isLt, add_zero]
  ext <;> simp [hd, hsk, hk, hs]

theorem vOff_decode (t : Fin S.numTriples) :
    S.maxOr ≤ S.vOff t ∧
      (S.vOff t - S.maxOr) / S.blockCap = t.1 ∧
      (S.vOff t - S.maxOr) % S.blockCap = 0 := by
  have hbc : 0 < S.blockCap := by dsimp [blockCap]; omega
  have hsub : S.vOff t - S.maxOr = t.1 * S.blockCap := by dsimp [vOff]; omega
  exact ⟨by dsimp [vOff]; omega, by rw [hsub]; exact Nat.mul_div_cancel t.1 hbc,
    by rw [hsub]; exact Nat.mul_mod_left t.1 _⟩

theorem uOff_decode (t : Fin S.numTriples) :
    S.maxOr ≤ S.uOff t ∧
      (S.uOff t - S.maxOr) / S.blockCap = t.1 ∧
      (S.uOff t - S.maxOr) % S.blockCap = 1 := by
  have hbc : 0 < S.blockCap := by dsimp [blockCap]; omega
  have hr1 : 1 < S.blockCap := by dsimp [blockCap]; omega
  have hsub : S.uOff t - S.maxOr = t.1 * S.blockCap + 1 := by dsimp [uOff]; omega
  exact ⟨by dsimp [uOff]; omega,
    by rw [hsub, mul_comm t.1 _, Nat.mul_add_div hbc, Nat.div_eq_of_lt hr1, add_zero],
    by rw [hsub, mul_comm t.1 _, Nat.mul_add_mod, Nat.mod_eq_of_lt hr1]⟩

theorem intVOff_decode (t : Fin S.numTriples) {u : ℕ} (hu : u < S.maxIntV) :
    S.maxOr ≤ S.intVOff t u ∧
      (S.intVOff t u - S.maxOr) / S.blockCap = t.1 ∧
      (S.intVOff t u - S.maxOr) % S.blockCap = 2 + u := by
  have hbc : 0 < S.blockCap := by dsimp [blockCap]; omega
  have hr : 2 + u < S.blockCap := by dsimp [blockCap]; omega
  have hsub : S.intVOff t u - S.maxOr = t.1 * S.blockCap + (2 + u) := by dsimp [intVOff]; omega
  exact ⟨by dsimp [intVOff]; omega,
    by rw [hsub, mul_comm t.1 _, Nat.mul_add_div hbc, Nat.div_eq_of_lt hr, add_zero],
    by rw [hsub, mul_comm t.1 _, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]⟩

theorem intUOff_decode (t : Fin S.numTriples) {u : ℕ} (hu : u < S.maxIntU) :
    S.maxOr ≤ S.intUOff t u ∧
      (S.intUOff t u - S.maxOr) / S.blockCap = t.1 ∧
      (S.intUOff t u - S.maxOr) % S.blockCap = 2 + S.maxIntV + u := by
  have hbc : 0 < S.blockCap := by dsimp [blockCap]; omega
  have hr : 2 + S.maxIntV + u < S.blockCap := by dsimp [blockCap]; omega
  have hsub : S.intUOff t u - S.maxOr = t.1 * S.blockCap + (2 + S.maxIntV + u) := by
    dsimp [intUOff]; omega
  exact ⟨by dsimp [intUOff]; omega,
    by rw [hsub, mul_comm t.1 _, Nat.mul_add_div hbc, Nat.div_eq_of_lt hr, add_zero],
    by rw [hsub, mul_comm t.1 _, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]⟩

/-- Signature-set index $f^c_k(s) \in \mathrm{Fin}\ B$ read from `satTuples S.B c`. -/
@[expose]
def tupleEntry (c : Constraint (List (List ℕ)) ℕ) (k s : ℕ) : Fin S.B :=
  ⟨(((satTuples S.B c).getD k []).getD s 0) % S.B, Nat.mod_lt _ (by have := S.hB; omega)⟩

theorem tupleEntry_val (c : Constraint (List (List ℕ)) ℕ) (k s : ℕ) :
    (S.tupleEntry c k s).1 = (((satTuples S.B c).getD k []).getD s 0) % S.B :=
  rfl

/-- Active guard for a $V$-vertex at `(s, k, d)` in constraint `c`. -/
@[expose]
noncomputable def activeV (c : Constraint (List (List ℕ)) ℕ) (s : Fin q) (k : Fin (S.B ^ q))
    (d : Fin S.rI) : Bool :=
  let xc := clauseVars c
  let p := (satTuples S.B c).length
  decide (s.1 < xc.length) && decide (k.1 < p) && decide (p ≤ S.B ^ q) &&
    @decide (S.eI d ∈ (S.sigEquiv (S.tupleEntry c k.1 s.1)).1) (Classical.propDecidable _)

theorem activeV_eq_true_iff (c : Constraint (List (List ℕ)) ℕ) (s : Fin q) (k : Fin (S.B ^ q))
    (d : Fin S.rI) :
    S.activeV c s k d = true ↔
      s.1 < (clauseVars c).length ∧ k.1 < (satTuples S.B c).length ∧
        (satTuples S.B c).length ≤ S.B ^ q ∧
        S.eI d ∈ (S.sigEquiv (S.tupleEntry c k.1 s.1)).1 := by
  classical
  simp only [activeV, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

/-- Active guard for a $U$-vertex at `(s, k, d)` in constraint `c`. -/
@[expose]
noncomputable def activeU (c : Constraint (List (List ℕ)) ℕ) (s : Fin q) (k : Fin (S.B ^ q))
    (d : Fin S.rI) : Bool :=
  let xc := clauseVars c
  let p := (satTuples S.B c).length
  decide (s.1 < xc.length) && decide (k.1 < p) && decide (p ≤ S.B ^ q) &&
    @decide (S.eI d ∈ sigSet S.Hi (S.sigEquiv (S.tupleEntry c k.1 s.1)).1)
      (Classical.propDecidable _)

theorem activeU_eq_true_iff (c : Constraint (List (List ℕ)) ℕ) (s : Fin q) (k : Fin (S.B ^ q))
    (d : Fin S.rI) :
    S.activeU c s k d = true ↔
      s.1 < (clauseVars c).length ∧ k.1 < (satTuples S.B c).length ∧
        (satTuples S.B c).length ≤ S.B ^ q ∧
        S.eI d ∈ sigSet S.Hi (S.sigEquiv (S.tupleEntry c k.1 s.1)).1 := by
  classical
  simp only [activeU, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

/-- Clamped `orGad` size index `min p (B ^ q) : Fin (B ^ q + 1)`. -/
@[expose]
def pFinOf (c : Constraint (List (List ℕ)) ℕ) : Fin (S.B ^ q + 1) :=
  ⟨min (satTuples S.B c).length (S.B ^ q), Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩

@[simp]
theorem pFinOf_val (c : Constraint (List (List ℕ)) ℕ) :
    (S.pFinOf c).1 = min (satTuples S.B c).length (S.B ^ q) :=
  rfl

/-- Vertex ID of `r^j_k` in iteration `j`. -/
@[expose]
def rVert (j : ℕ) (p : Fin (S.B ^ q + 1)) (k : Fin p.1) : ℕ :=
  j * S.stride + ((S.eOr p).symm ((S.orGad p).rEmb k)).1

theorem rVert_apply (j : ℕ) (p : Fin (S.B ^ q + 1)) (k : Fin p.1) :
    S.rVert j p k = j * S.stride + ((S.eOr p).symm ((S.orGad p).rEmb k)).1 :=
  rfl

/-- Embedding of `(S.impV d).Vertex` into iteration `j`'s vertex IDs. -/
@[expose]
noncomputable def embedImpV (j : ℕ) (p : Fin (S.B ^ q + 1)) (k : Fin p.1)
    (t : Fin S.numTriples) (d : Fin S.rI) (v : (S.impV d).Vertex) : ℕ :=
  @dite _ (v = (S.impV d).p) (Classical.propDecidable _)
    (fun _ ↦ S.rVert j p k)
    (fun hp ↦
      @dite _ (v = (S.impV d).q) (Classical.propDecidable _)
        (fun _ ↦ j * S.stride + S.vOff t)
        (fun hq ↦ j * S.stride + S.intVOff t ((S.eIntV d).symm ⟨v, hp, hq⟩).1))

@[simp]
theorem embedImpV_p (j : ℕ) (p : Fin (S.B ^ q + 1)) (k : Fin p.1)
    (t : Fin S.numTriples) (d : Fin S.rI) :
    S.embedImpV j p k t d (S.impV d).p = S.rVert j p k := by
  unfold embedImpV
  rw [dite_eq_left rfl]

@[simp]
theorem embedImpV_q (j : ℕ) (p : Fin (S.B ^ q + 1)) (k : Fin p.1)
    (t : Fin S.numTriples) (d : Fin S.rI) :
    S.embedImpV j p k t d (S.impV d).q = j * S.stride + S.vOff t := by
  unfold embedImpV
  rw [dite_eq_right (S.hpqV d).1.symm, dite_eq_left rfl]

theorem embedImpV_of_ne (j : ℕ) (p : Fin (S.B ^ q + 1)) (k : Fin p.1)
    (t : Fin S.numTriples) (d : Fin S.rI) {v : (S.impV d).Vertex}
    (hp : v ≠ (S.impV d).p) (hq : v ≠ (S.impV d).q) :
    S.embedImpV j p k t d v = j * S.stride + S.intVOff t ((S.eIntV d).symm ⟨v, hp, hq⟩).1 := by
  unfold embedImpV
  rw [dite_eq_right hp, dite_eq_right hq]

/-- Embedding of `(S.impU d).Vertex` into iteration `j`'s vertex IDs. -/
@[expose]
noncomputable def embedImpU (j : ℕ) (p : Fin (S.B ^ q + 1)) (k : Fin p.1)
    (t : Fin S.numTriples) (d : Fin S.rI) (v : (S.impU d).Vertex) : ℕ :=
  @dite _ (v = (S.impU d).p) (Classical.propDecidable _)
    (fun _ ↦ S.rVert j p k)
    (fun hp ↦
      @dite _ (v = (S.impU d).q) (Classical.propDecidable _)
        (fun _ ↦ j * S.stride + S.uOff t)
        (fun hq ↦ j * S.stride + S.intUOff t ((S.eIntU d).symm ⟨v, hp, hq⟩).1))

@[simp]
theorem embedImpU_p (j : ℕ) (p : Fin (S.B ^ q + 1)) (k : Fin p.1)
    (t : Fin S.numTriples) (d : Fin S.rI) :
    S.embedImpU j p k t d (S.impU d).p = S.rVert j p k := by
  unfold embedImpU
  rw [dite_eq_left rfl]

@[simp]
theorem embedImpU_q (j : ℕ) (p : Fin (S.B ^ q + 1)) (k : Fin p.1)
    (t : Fin S.numTriples) (d : Fin S.rI) :
    S.embedImpU j p k t d (S.impU d).q = j * S.stride + S.uOff t := by
  unfold embedImpU
  rw [dite_eq_right (S.hpqU d).1.symm, dite_eq_left rfl]

theorem embedImpU_of_ne (j : ℕ) (p : Fin (S.B ^ q + 1)) (k : Fin p.1)
    (t : Fin S.numTriples) (d : Fin S.rI) {v : (S.impU d).Vertex}
    (hp : v ≠ (S.impU d).p) (hq : v ≠ (S.impU d).q) :
    S.embedImpU j p k t d v = j * S.stride + S.intUOff t ((S.eIntU d).symm ⟨v, hp, hq⟩).1 := by
  unfold embedImpU
  rw [dite_eq_right hp, dite_eq_right hq]

theorem embedImpV_lt_stride (j : ℕ) (p : Fin (S.B ^ q + 1)) (k : Fin p.1)
    (t : Fin S.numTriples) (d : Fin S.rI) (v : (S.impV d).Vertex) :
    ∃ off < S.stride, S.embedImpV j p k t d v = j * S.stride + off := by
  unfold embedImpV
  split_ifs with hp hq
  · refine ⟨((S.eOr p).symm ((S.orGad p).rEmb k)).1, ?_, rfl⟩
    exact lt_trans ((S.eOr p).symm _).isLt ((S.nOr_lt_maxOr p).trans_le (Nat.le_add_right _ _))
  · exact ⟨S.vOff t, S.vOff_lt_stride t, rfl⟩
  · refine ⟨S.intVOff t ((S.eIntV d).symm ⟨v, hp, hq⟩).1, ?_, rfl⟩
    exact S.intVOff_lt_stride t (lt_trans ((S.eIntV d).symm _).isLt (S.nIntV_lt_maxIntV d))

theorem embedImpU_lt_stride (j : ℕ) (p : Fin (S.B ^ q + 1)) (k : Fin p.1)
    (t : Fin S.numTriples) (d : Fin S.rI) (v : (S.impU d).Vertex) :
    ∃ off < S.stride, S.embedImpU j p k t d v = j * S.stride + off := by
  unfold embedImpU
  split_ifs with hp hq
  · refine ⟨((S.eOr p).symm ((S.orGad p).rEmb k)).1, ?_, rfl⟩
    exact lt_trans ((S.eOr p).symm _).isLt ((S.nOr_lt_maxOr p).trans_le (Nat.le_add_right _ _))
  · exact ⟨S.uOff t, S.uOff_lt_stride t, rfl⟩
  · refine ⟨S.intUOff t ((S.eIntU d).symm ⟨v, hp, hq⟩).1, ?_, rfl⟩
    exact S.intUOff_lt_stride t (lt_trans ((S.eIntU d).symm _).isLt (S.nIntU_lt_maxIntU d))

theorem embedImpV_injective (j : ℕ) (p : Fin (S.B ^ q + 1)) (k : Fin p.1)
    (t : Fin S.numTriples) (d : Fin S.rI) : Injective (S.embedImpV j p k t d) := by
  intro v₁ v₂ h
  unfold embedImpV at h
  have hor_lt : ((S.eOr p).symm ((S.orGad p).rEmb k)).1 < S.maxOr :=
    lt_trans ((S.eOr p).symm _).isLt (S.nOr_lt_maxOr p)
  by_cases hp1 : v₁ = (S.impV d).p
  · rw [dite_eq_left hp1] at h
    by_cases hp2 : v₂ = (S.impV d).p
    · exact hp1.trans hp2.symm
    · rw [dite_eq_right hp2] at h
      by_cases hq2 : v₂ = (S.impV d).q
      · rw [dite_eq_left hq2] at h; dsimp [rVert, vOff] at h; omega
      · rw [dite_eq_right hq2] at h; dsimp [rVert, intVOff] at h; omega
  · rw [dite_eq_right hp1] at h
    by_cases hq1 : v₁ = (S.impV d).q
    · rw [dite_eq_left hq1] at h
      by_cases hp2 : v₂ = (S.impV d).p
      · rw [dite_eq_left hp2] at h; dsimp [rVert, vOff] at h; omega
      · rw [dite_eq_right hp2] at h
        by_cases hq2 : v₂ = (S.impV d).q
        · exact hq1.trans hq2.symm
        · rw [dite_eq_right hq2] at h; dsimp [vOff, intVOff] at h; omega
    · rw [dite_eq_right hq1] at h
      by_cases hp2 : v₂ = (S.impV d).p
      · rw [dite_eq_left hp2] at h; dsimp [rVert, intVOff] at h; omega
      · rw [dite_eq_right hp2] at h
        by_cases hq2 : v₂ = (S.impV d).q
        · rw [dite_eq_left hq2] at h; dsimp [vOff, intVOff] at h; omega
        · rw [dite_eq_right hq2] at h
          dsimp [intVOff] at h
          have heq : (S.eIntV d).symm ⟨v₁, hp1, hq1⟩ = (S.eIntV d).symm ⟨v₂, hp2, hq2⟩ :=
            Fin.ext (by omega)
          exact congrArg Subtype.val ((S.eIntV d).symm.injective heq)

theorem embedImpU_injective (j : ℕ) (p : Fin (S.B ^ q + 1)) (k : Fin p.1)
    (t : Fin S.numTriples) (d : Fin S.rI) : Injective (S.embedImpU j p k t d) := by
  intro v₁ v₂ h
  unfold embedImpU at h
  have hor_lt : ((S.eOr p).symm ((S.orGad p).rEmb k)).1 < S.maxOr :=
    lt_trans ((S.eOr p).symm _).isLt (S.nOr_lt_maxOr p)
  by_cases hp1 : v₁ = (S.impU d).p
  · rw [dite_eq_left hp1] at h
    by_cases hp2 : v₂ = (S.impU d).p
    · exact hp1.trans hp2.symm
    · rw [dite_eq_right hp2] at h
      by_cases hq2 : v₂ = (S.impU d).q
      · rw [dite_eq_left hq2] at h; dsimp [rVert, uOff] at h; omega
      · rw [dite_eq_right hq2] at h; dsimp [rVert, intUOff] at h; omega
  · rw [dite_eq_right hp1] at h
    by_cases hq1 : v₁ = (S.impU d).q
    · rw [dite_eq_left hq1] at h
      by_cases hp2 : v₂ = (S.impU d).p
      · rw [dite_eq_left hp2] at h; dsimp [rVert, uOff] at h; omega
      · rw [dite_eq_right hp2] at h
        by_cases hq2 : v₂ = (S.impU d).q
        · exact hq1.trans hq2.symm
        · rw [dite_eq_right hq2] at h; dsimp [uOff, intUOff] at h; omega
    · rw [dite_eq_right hq1] at h
      by_cases hp2 : v₂ = (S.impU d).p
      · rw [dite_eq_left hp2] at h; dsimp [rVert, intUOff] at h; omega
      · rw [dite_eq_right hp2] at h
        by_cases hq2 : v₂ = (S.impU d).q
        · rw [dite_eq_left hq2] at h; dsimp [uOff, intUOff] at h; omega
        · rw [dite_eq_right hq2] at h
          dsimp [intUOff] at h
          have heq : (S.eIntU d).symm ⟨v₁, hp1, hq1⟩ = (S.eIntU d).symm ⟨v₂, hp2, hq2⟩ :=
            Fin.ext (by omega)
          exact congrArg Subtype.val ((S.eIntU d).symm.injective heq)

/-- Intra-iteration edges emitted at iteration `j` for constraint `c`. -/
@[expose]
noncomputable def iterEdges (c : Constraint (List (List ℕ)) ℕ) (j : ℕ) : List (ℕ × ℕ) :=
  let p := S.pFinOf c
  let orEs : List (ℕ × ℕ) :=
    (List.finRange (S.nOr p)).flatMap fun u₁ ↦
      (List.finRange (S.nOr p)).filterMap fun u₂ ↦
        if @decide ((S.orGad p).graph.Adj (S.eOr p u₁) (S.eOr p u₂)) (Classical.propDecidable _)
        then some (j * S.stride + u₁.1, j * S.stride + u₂.1)
        else none
  let impEs : List (ℕ × ℕ) :=
    (List.finRange q).flatMap fun s ↦
      (List.finRange (S.B ^ q)).flatMap fun k ↦
        (List.finRange S.rI).flatMap fun d ↦
          let t := S.tripleIdx s k d
          let vEs : List (ℕ × ℕ) :=
            if hkp : k.1 < p.1 then
              if S.activeV c s k d then
                (List.finRange (S.nAllV d)).flatMap fun x ↦
                  (List.finRange (S.nAllV d)).filterMap fun y ↦
                    if @decide ((S.impV d).graph.Adj (S.eAllV d x) (S.eAllV d y))
                      (Classical.propDecidable _) then
                      some (S.embedImpV j p ⟨k.1, hkp⟩ t d (S.eAllV d x),
                            S.embedImpV j p ⟨k.1, hkp⟩ t d (S.eAllV d y))
                    else none
              else []
            else []
          let uEs : List (ℕ × ℕ) :=
            if hkp : k.1 < p.1 then
              if S.activeU c s k d then
                (List.finRange (S.nAllU d)).flatMap fun x ↦
                  (List.finRange (S.nAllU d)).filterMap fun y ↦
                    if @decide ((S.impU d).graph.Adj (S.eAllU d x) (S.eAllU d y))
                      (Classical.propDecidable _) then
                      some (S.embedImpU j p ⟨k.1, hkp⟩ t d (S.eAllU d x),
                            S.embedImpU j p ⟨k.1, hkp⟩ t d (S.eAllU d y))
                    else none
              else []
            else []
          vEs ++ uEs
  orEs ++ impEs

/-- Intra-iteration precolorings emitted at iteration `j` for constraint `c`. -/
@[expose]
noncomputable def iterPre (c : Constraint (List (List ℕ)) ℕ) (j : ℕ) : List (ℕ × V) :=
  let p := S.pFinOf c
  let orPs : List (ℕ × V) :=
    (List.finRange (S.nOr p)).filterMap fun u ↦
      ((S.orGad p).precolor (S.eOr p u)).map fun col ↦ (j * S.stride + u.1, col)
  let impPs : List (ℕ × V) :=
    (List.finRange q).flatMap fun s ↦
      (List.finRange (S.B ^ q)).flatMap fun k ↦
        (List.finRange S.rI).flatMap fun d ↦
          let t := S.tripleIdx s k d
          let vPs : List (ℕ × V) :=
            if k.1 < p.1 && S.activeV c s k d then
              (List.finRange (S.nIntV d)).filterMap fun u ↦
                ((S.impV d).precolor (S.eIntV d u).1).map fun col ↦
                  (j * S.stride + S.intVOff t u.1, col)
            else []
          let uPs : List (ℕ × V) :=
            if k.1 < p.1 && S.activeU c s k d then
              (List.finRange (S.nIntU d)).filterMap fun u ↦
                ((S.impU d).precolor (S.eIntU d u).1).map fun col ↦
                  (j * S.stride + S.intUOff t u.1, col)
            else []
          vPs ++ uPs
  orPs ++ impPs

/-- Cross-iteration edges `(z_V, z_U)` for matching variables across `j₁ < j₂ < L`. -/
@[expose]
noncomputable def crossEdges (φ' : CSP (List (List ℕ)) ℕ) (L : ℕ) : List (ℕ × ℕ) :=
  (List.range L).flatMap fun j₁ ↦
    (List.range L).flatMap fun j₂ ↦
      if j₁ < j₂ then
        let c₁ := φ'.getD (j₁ % φ'.length) ⟨[], []⟩
        let c₂ := φ'.getD (j₂ % φ'.length) ⟨[], []⟩
        (List.finRange q).flatMap fun s₁ ↦
          (List.finRange (S.B ^ q)).flatMap fun k₁ ↦
            (List.finRange S.rI).flatMap fun d₁ ↦
              if S.activeV c₁ s₁ k₁ d₁ then
                (List.finRange q).flatMap fun s₂ ↦
                  (List.finRange (S.B ^ q)).flatMap fun k₂ ↦
                    (List.finRange S.rI).filterMap fun d₂ ↦
                      if S.activeU c₂ s₂ k₂ d₂ &&
                          ((clauseVars c₁).getD s₁.1 0 == (clauseVars c₂).getD s₂.1 0) then
                        some (j₁ * S.stride + S.vOff (S.tripleIdx s₁ k₁ d₁),
                              j₂ * S.stride + S.uOff (S.tripleIdx s₂ k₂ d₂))
                      else none
              else []
      else []

/-- Main-branch construction `(G_φ, h')` on dense-relabeled `φ'`. -/
@[expose]
noncomputable def buildMainHomExt (φ' : CSP (List (List ℕ)) ℕ) : HomExtInst V :=
  let m := φ'.length
  let n := φ'.numVars
  let L := m * (n * S.rI + 1)
  { graph :=
      { vertices := List.range (L * S.stride)
        edges :=
          ((List.range L).flatMap fun j ↦ S.iterEdges (φ'.getD (j % m) ⟨[], []⟩) j) ++
            S.crossEdges φ' L }
    precolor := (List.range L).flatMap fun j ↦ S.iterPre (φ'.getD (j % m) ⟨[], []⟩) j }

@[simp]
theorem buildMainHomExt_vertices (φ' : CSP (List (List ℕ)) ℕ) :
    (S.buildMainHomExt φ').graph.vertices =
      List.range ((φ'.length * (φ'.numVars * S.rI + 1)) * S.stride) :=
  rfl

@[simp]
theorem buildMainHomExt_edges (φ' : CSP (List (List ℕ)) ℕ) :
    (S.buildMainHomExt φ').graph.edges =
      ((List.range (φ'.length * (φ'.numVars * S.rI + 1))).flatMap fun j ↦
        S.iterEdges (φ'.getD (j % φ'.length) ⟨[], []⟩) j) ++
      S.crossEdges φ' (φ'.length * (φ'.numVars * S.rI + 1)) :=
  rfl

@[simp]
theorem buildMainHomExt_precolor (φ' : CSP (List (List ℕ)) ℕ) :
    (S.buildMainHomExt φ').precolor =
      (List.range (φ'.length * (φ'.numVars * S.rI + 1))).flatMap fun j ↦
        S.iterPre (φ'.getD (j % φ'.length) ⟨[], []⟩) j :=
  rfl

/-- Full Section 5.2 reduction $\varphi \mapsto (G_\varphi, h')$ from `CSP (List (List ℕ)) ℕ` to
`HomExtInst V`. -/
@[expose]
noncomputable def qcspToHomExt (φ : CSP (List (List ℕ)) ℕ) : HomExtInst V :=
  if !(φ.all fun c ↦ decide (c.scope.length ≤ q)) then
    S.noInst
  else if φ.isEmpty then
    emptyHomExtInst V
  else if φ.numVars == 0 then
    if φ.all fun c ↦ decide ([] ∈ c.rel) then emptyHomExtInst V else S.noInst
  else
    let φ' := φ.denseRelabel
    if !(φ'.all fun c ↦ !(satTuples S.B c).isEmpty) then
      S.noInst
    else
      S.buildMainHomExt φ'

theorem qcspToHomExt_of_not_all_le {φ : CSP (List (List ℕ)) ℕ}
    (h : (φ.all fun c ↦ decide (c.scope.length ≤ q)) = false) :
    S.qcspToHomExt φ = S.noInst := by
  simp [qcspToHomExt, h]

theorem qcspToHomExt_of_isEmpty {φ : CSP (List (List ℕ)) ℕ}
    (h1 : (φ.all fun c ↦ decide (c.scope.length ≤ q)) = true) (h2 : φ.isEmpty = true) :
    S.qcspToHomExt φ = emptyHomExtInst V := by
  simp [qcspToHomExt, h1, h2]

theorem qcspToHomExt_of_numVars_zero_sat {φ : CSP (List (List ℕ)) ℕ}
    (h1 : (φ.all fun c ↦ decide (c.scope.length ≤ q)) = true)
    (h2 : φ.isEmpty = false) (h3 : (φ.numVars == 0) = true)
    (h4 : (φ.all fun c ↦ decide ([] ∈ c.rel)) = true) :
    S.qcspToHomExt φ = emptyHomExtInst V := by
  unfold qcspToHomExt
  rw [h1, h2, h3, h4]; rfl

theorem qcspToHomExt_of_numVars_zero_unsat {φ : CSP (List (List ℕ)) ℕ}
    (h1 : (φ.all fun c ↦ decide (c.scope.length ≤ q)) = true)
    (h2 : φ.isEmpty = false) (h3 : (φ.numVars == 0) = true)
    (h4 : (φ.all fun c ↦ decide ([] ∈ c.rel)) = false) :
    S.qcspToHomExt φ = S.noInst := by
  unfold qcspToHomExt
  rw [h1, h2, h3, h4]; rfl

theorem qcspToHomExt_of_unsat_clause {φ : CSP (List (List ℕ)) ℕ}
    (h1 : (φ.all fun c ↦ decide (c.scope.length ≤ q)) = true)
    (h2 : φ.isEmpty = false) (h3 : (φ.numVars == 0) = false)
    (h4 : (φ.denseRelabel.all fun c ↦ !(satTuples S.B c).isEmpty) = false) :
    S.qcspToHomExt φ = S.noInst := by
  unfold qcspToHomExt
  rw [h1, h2, h3]
  dsimp only
  rw [h4]; rfl

theorem qcspToHomExt_of_main {φ : CSP (List (List ℕ)) ℕ}
    (h1 : (φ.all fun c ↦ decide (c.scope.length ≤ q)) = true)
    (h2 : φ.isEmpty = false) (h3 : (φ.numVars == 0) = false)
    (h4 : (φ.denseRelabel.all fun c ↦ !(satTuples S.B c).isEmpty) = true) :
    S.qcspToHomExt φ = S.buildMainHomExt φ.denseRelabel := by
  unfold qcspToHomExt
  rw [h1, h2, h3]
  dsimp only
  rw [h4]; rfl

theorem mem_iterEdges_iff (c : Constraint (List (List ℕ)) ℕ) (j u v : ℕ) :
    (u, v) ∈ S.iterEdges c j ↔
      (∃ u₁ u₂ : Fin (S.nOr (S.pFinOf c)),
        (S.orGad (S.pFinOf c)).graph.Adj (S.eOr (S.pFinOf c) u₁) (S.eOr (S.pFinOf c) u₂) ∧
        u = j * S.stride + u₁.1 ∧ v = j * S.stride + u₂.1) ∨
      (∃ (s : Fin q) (k : Fin (S.B ^ q)) (d : Fin S.rI) (hkp : k.1 < (S.pFinOf c).1),
        (S.activeV c s k d = true ∧
          ∃ x y : (S.impV d).Vertex, (S.impV d).graph.Adj x y ∧
            u = S.embedImpV j (S.pFinOf c) ⟨k.1, hkp⟩ (S.tripleIdx s k d) d x ∧
            v = S.embedImpV j (S.pFinOf c) ⟨k.1, hkp⟩ (S.tripleIdx s k d) d y) ∨
        (S.activeU c s k d = true ∧
          ∃ x y : (S.impU d).Vertex, (S.impU d).graph.Adj x y ∧
            u = S.embedImpU j (S.pFinOf c) ⟨k.1, hkp⟩ (S.tripleIdx s k d) d x ∧
            v = S.embedImpU j (S.pFinOf c) ⟨k.1, hkp⟩ (S.tripleIdx s k d) d y)) := by
  classical
  simp only [iterEdges, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and,
    List.mem_filterMap]
  refine or_congr ?_ ?_
  · constructor
    · rintro ⟨u₁, u₂, hif⟩
      split_ifs at hif with hadj
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hif)
      exact ⟨u₁, u₂, of_decide_eq_true hadj, rfl, rfl⟩
    · rintro ⟨u₁, u₂, hadj, rfl, rfl⟩
      exact ⟨u₁, u₂, by simp [hadj]⟩
  · refine exists_congr fun s ↦ exists_congr fun k ↦ exists_congr fun d ↦ ?_
    constructor
    · rintro (hv | hu)
      · by_cases hkp : k.1 < (S.pFinOf c).1
        · rw [dite_eq_left hkp] at hv
          by_cases hact : S.activeV c s k d = true
          · rw [ite_eq_left hact] at hv
            simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_filterMap] at hv
            obtain ⟨x, y, hif⟩ := hv
            split_ifs at hif with hadj
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hif)
            exact ⟨hkp, Or.inl ⟨hact, _, _, of_decide_eq_true hadj, rfl, rfl⟩⟩
          · rw [ite_eq_right hact] at hv; cases hv
        · rw [dite_eq_right hkp] at hv; cases hv
      · by_cases hkp : k.1 < (S.pFinOf c).1
        · rw [dite_eq_left hkp] at hu
          by_cases hact : S.activeU c s k d = true
          · rw [ite_eq_left hact] at hu
            simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_filterMap] at hu
            obtain ⟨x, y, hif⟩ := hu
            split_ifs at hif with hadj
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hif)
            exact ⟨hkp, Or.inr ⟨hact, _, _, of_decide_eq_true hadj, rfl, rfl⟩⟩
          · rw [ite_eq_right hact] at hu; cases hu
        · rw [dite_eq_right hkp] at hu; cases hu
    · rintro ⟨hkp, ⟨hact, x, y, hadj, rfl, rfl⟩ | ⟨hact, x, y, hadj, rfl, rfl⟩⟩
      · refine Or.inl ?_
        rw [dite_eq_left hkp, ite_eq_left hact]
        simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_filterMap]
        exact ⟨(S.eAllV d).symm x, (S.eAllV d).symm y, by simp [hadj]⟩
      · refine Or.inr ?_
        rw [dite_eq_left hkp, ite_eq_left hact]
        simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_filterMap]
        exact ⟨(S.eAllU d).symm x, (S.eAllU d).symm y, by simp [hadj]⟩

theorem mem_iterPre_iff (c : Constraint (List (List ℕ)) ℕ) (j v : ℕ) (col : V) :
    (v, col) ∈ S.iterPre c j ↔
      (∃ u : Fin (S.nOr (S.pFinOf c)),
        (S.orGad (S.pFinOf c)).precolor (S.eOr (S.pFinOf c) u) = some col ∧
        v = j * S.stride + u.1) ∨
      (∃ (s : Fin q) (k : Fin (S.B ^ q)) (d : Fin S.rI),
        k.1 < (S.pFinOf c).1 ∧
        ((S.activeV c s k d = true ∧
            ∃ u : Fin (S.nIntV d), (S.impV d).precolor (S.eIntV d u).1 = some col ∧
              v = j * S.stride + S.intVOff (S.tripleIdx s k d) u.1) ∨
         (S.activeU c s k d = true ∧
            ∃ u : Fin (S.nIntU d), (S.impU d).precolor (S.eIntU d u).1 = some col ∧
              v = j * S.stride + S.intUOff (S.tripleIdx s k d) u.1))) := by
  simp only [iterPre, List.mem_append, List.mem_filterMap, List.mem_finRange, true_and,
    Option.map_eq_some_iff, List.mem_flatMap]
  refine or_congr ?_ ?_
  · constructor
    · rintro ⟨u, col', hpre, heq⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact ⟨u, hpre, rfl⟩
    · rintro ⟨u, hpre, rfl⟩
      exact ⟨u, col, hpre, rfl⟩
  · refine exists_congr fun s ↦ exists_congr fun k ↦ exists_congr fun d ↦ ?_
    constructor
    · rintro (hv | hu)
      · by_cases hkv : (decide (k.1 < (S.pFinOf c).1) && S.activeV c s k d) = true
        · rw [ite_eq_left hkv] at hv
          rw [Bool.and_eq_true, decide_eq_true_eq] at hkv
          simp only [List.mem_filterMap, List.mem_finRange, true_and, Option.map_eq_some_iff] at hv
          obtain ⟨u, col', hpre, heq⟩ := hv
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          exact ⟨hkv.1, Or.inl ⟨hkv.2, u, hpre, rfl⟩⟩
        · rw [ite_eq_right hkv] at hv; cases hv
      · by_cases hku : (decide (k.1 < (S.pFinOf c).1) && S.activeU c s k d) = true
        · rw [ite_eq_left hku] at hu
          rw [Bool.and_eq_true, decide_eq_true_eq] at hku
          simp only [List.mem_filterMap, List.mem_finRange, true_and, Option.map_eq_some_iff] at hu
          obtain ⟨u, col', hpre, heq⟩ := hu
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          exact ⟨hku.1, Or.inr ⟨hku.2, u, hpre, rfl⟩⟩
        · rw [ite_eq_right hku] at hu; cases hu
    · rintro ⟨hkp, ⟨hact, u, hpre, rfl⟩ | ⟨hact, u, hpre, rfl⟩⟩
      · refine Or.inl ?_
        have hkv : (decide (k.1 < (S.pFinOf c).1) && S.activeV c s k d) = true := by
          rw [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hkp, hact⟩
        rw [ite_eq_left hkv]
        simp only [List.mem_filterMap, List.mem_finRange, true_and, Option.map_eq_some_iff]
        exact ⟨u, col, hpre, rfl⟩
      · refine Or.inr ?_
        have hku : (decide (k.1 < (S.pFinOf c).1) && S.activeU c s k d) = true := by
          rw [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hkp, hact⟩
        rw [ite_eq_left hku]
        simp only [List.mem_filterMap, List.mem_finRange, true_and, Option.map_eq_some_iff]
        exact ⟨u, col, hpre, rfl⟩

theorem mem_crossEdges_iff (φ' : CSP (List (List ℕ)) ℕ) (L u v : ℕ) :
    (u, v) ∈ S.crossEdges φ' L ↔
      ∃ j₁ < L, ∃ j₂ < L, j₁ < j₂ ∧
        ∃ (s₁ : Fin q) (k₁ : Fin (S.B ^ q)) (d₁ : Fin S.rI)
          (s₂ : Fin q) (k₂ : Fin (S.B ^ q)) (d₂ : Fin S.rI),
          S.activeV (φ'.getD (j₁ % φ'.length) ⟨[], []⟩) s₁ k₁ d₁ = true ∧
          S.activeU (φ'.getD (j₂ % φ'.length) ⟨[], []⟩) s₂ k₂ d₂ = true ∧
          (clauseVars (φ'.getD (j₁ % φ'.length) ⟨[], []⟩)).getD s₁.1 0 =
            (clauseVars (φ'.getD (j₂ % φ'.length) ⟨[], []⟩)).getD s₂.1 0 ∧
          u = j₁ * S.stride + S.vOff (S.tripleIdx s₁ k₁ d₁) ∧
          v = j₂ * S.stride + S.uOff (S.tripleIdx s₂ k₂ d₂) := by
  dsimp only [crossEdges]
  simp only [List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨j₁, hj₁, j₂, hj₂, h12_mem⟩
    by_cases h12 : j₁ < j₂
    · rw [ite_eq_left h12] at h12_mem
      simp only [List.mem_flatMap, List.mem_finRange, true_and] at h12_mem
      obtain ⟨s₁, k₁, d₁, hv_mem⟩ := h12_mem
      by_cases ha1 : S.activeV (φ'.getD (j₁ % φ'.length) ⟨[], []⟩) s₁ k₁ d₁ = true
      · rw [ite_eq_left ha1] at hv_mem
        simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_filterMap] at hv_mem
        obtain ⟨s₂, k₂, d₂, hu_eq⟩ := hv_mem
        by_cases ha2 : (S.activeU (φ'.getD (j₂ % φ'.length) ⟨[], []⟩) s₂ k₂ d₂ &&
            ((clauseVars (φ'.getD (j₁ % φ'.length) ⟨[], []⟩)).getD s₁.1 0 ==
              (clauseVars (φ'.getD (j₂ % φ'.length) ⟨[], []⟩)).getD s₂.1 0)) = true
        · rw [ite_eq_left ha2] at hu_eq
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hu_eq)
          rw [Bool.and_eq_true, beq_iff_eq] at ha2
          exact ⟨j₁, hj₁, j₂, hj₂, h12, s₁, k₁, d₁, s₂, k₂, d₂, ha1, ha2.1, ha2.2, rfl, rfl⟩
        · rw [ite_eq_right ha2] at hu_eq; cases hu_eq
      · rw [ite_eq_right ha1] at hv_mem; cases hv_mem
    · rw [ite_eq_right h12] at h12_mem; cases h12_mem
  · rintro ⟨j₁, hj₁, j₂, hj₂, h12, s₁, k₁, d₁, s₂, k₂, d₂, ha1, ha2, hvar, rfl, rfl⟩
    refine ⟨j₁, hj₁, j₂, hj₂, ?_⟩
    rw [ite_eq_left h12]
    simp only [List.mem_flatMap, List.mem_finRange, true_and]
    refine ⟨s₁, k₁, d₁, ?_⟩
    rw [ite_eq_left ha1]
    simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_filterMap]
    refine ⟨s₂, k₂, d₂, ?_⟩
    have hcond : (S.activeU (φ'.getD (j₂ % φ'.length) ⟨[], []⟩) s₂ k₂ d₂ &&
        ((clauseVars (φ'.getD (j₁ % φ'.length) ⟨[], []⟩)).getD s₁.1 0 ==
          (clauseVars (φ'.getD (j₂ % φ'.length) ⟨[], []⟩)).getD s₂.1 0)) = true := by
      rw [Bool.and_eq_true, beq_iff_eq]
      exact ⟨ha2, hvar⟩
    rw [ite_eq_left hcond]

private lemma embedImpV_eq_add_zero (j : ℕ) (p : Fin (S.B ^ q + 1)) (k : Fin p.1)
    (t : Fin S.numTriples) (d : Fin S.rI) (v : (S.impV d).Vertex) :
    S.embedImpV j p k t d v = j * S.stride + S.embedImpV 0 p k t d v := by
  by_cases hp : v = (S.impV d).p
  · subst hp; simp [rVert]
  · by_cases hq : v = (S.impV d).q
    · subst hq; simp
    · simp [S.embedImpV_of_ne _ _ _ _ _ hp hq]

private lemma embedImpU_eq_add_zero (j : ℕ) (p : Fin (S.B ^ q + 1)) (k : Fin p.1)
    (t : Fin S.numTriples) (d : Fin S.rI) (v : (S.impU d).Vertex) :
    S.embedImpU j p k t d v = j * S.stride + S.embedImpU 0 p k t d v := by
  by_cases hp : v = (S.impU d).p
  · subst hp; simp [rVert]
  · by_cases hq : v = (S.impU d).q
    · subst hq; simp
    · simp [S.embedImpU_of_ne _ _ _ _ _ hp hq]

theorem iterEdges_eq_map_zero (c : Constraint (List (List ℕ)) ℕ) (j : ℕ) :
    S.iterEdges c j =
      (S.iterEdges c 0).map fun e ↦ (j * S.stride + e.1, j * S.stride + e.2) := by
  dsimp only [iterEdges]
  rw [List.map_append]
  congr 1
  · simp only [List.map_flatMap, List.map_filterMap]
    refine List.flatMap_congr fun u₁ _ ↦ List.filterMap_congr fun u₂ _ ↦ ?_
    split_ifs <;> simp
  · simp only [List.map_flatMap, List.map_append]
    refine List.flatMap_congr fun s _ ↦ List.flatMap_congr fun k _ ↦
      List.flatMap_congr fun d _ ↦ ?_
    congr 1
    · split_ifs with hkp
      · simp only [List.map_flatMap, List.map_filterMap]
        refine List.flatMap_congr fun x _ ↦ List.filterMap_congr fun y _ ↦ ?_
        split_ifs
        · rw [Option.map_some, S.embedImpV_eq_add_zero j, S.embedImpV_eq_add_zero j]
        · rfl
      all_goals rfl
    · split_ifs with hkp
      · simp only [List.map_flatMap, List.map_filterMap]
        refine List.flatMap_congr fun x _ ↦ List.filterMap_congr fun y _ ↦ ?_
        split_ifs
        · rw [Option.map_some, S.embedImpU_eq_add_zero j, S.embedImpU_eq_add_zero j]
        · rfl
      all_goals rfl

theorem iterPre_eq_map_zero (c : Constraint (List (List ℕ)) ℕ) (j : ℕ) :
    S.iterPre c j =
      (S.iterPre c 0).map fun p ↦ (j * S.stride + p.1, p.2) := by
  dsimp only [iterPre]
  rw [List.map_append]
  congr 1
  · simp only [List.map_filterMap]
    refine List.filterMap_congr fun u _ ↦ ?_
    rcases (S.orGad (S.pFinOf c)).precolor (S.eOr (S.pFinOf c) u) <;> simp
  · simp only [List.map_flatMap, List.map_append]
    refine List.flatMap_congr fun s _ ↦ List.flatMap_congr fun k _ ↦
      List.flatMap_congr fun d _ ↦ ?_
    congr 1
    · split_ifs
      · simp only [List.map_filterMap]
        refine List.filterMap_congr fun u _ ↦ ?_
        rcases (S.impV d).precolor (S.eIntV d u).1 <;> simp
      · rfl
    · split_ifs
      · simp only [List.map_filterMap]
        refine List.filterMap_congr fun u _ ↦ ?_
        rcases (S.impU d).precolor (S.eIntU d u).1 <;> simp
      · rfl

theorem iterEdges0_lt_stride (c : Constraint (List (List ℕ)) ℕ) {e : ℕ × ℕ}
    (he : e ∈ S.iterEdges c 0) : e.1 < S.stride ∧ e.2 < S.stride := by
  rcases e with ⟨e₁, e₂⟩
  rw [S.mem_iterEdges_iff] at he
  rcases he with ⟨u₁, u₂, _, rfl, rfl⟩ | ⟨s, k, d, hkp, ⟨_, x, y, _, rfl, rfl⟩ |
      ⟨_, x, y, _, rfl, rfl⟩⟩
  · have h1 := S.nOr_lt_maxOr (S.pFinOf c)
    exact ⟨by simp only [zero_mul,
      zero_add]; exact lt_trans u₁.isLt (h1.trans_le (Nat.le_add_right _ _)),
      by simp only [zero_mul,
        zero_add]; exact lt_trans u₂.isLt (h1.trans_le (Nat.le_add_right _ _))⟩
  · obtain ⟨off₁, h1, heq1⟩ := S.embedImpV_lt_stride 0 _ ⟨k.1, hkp⟩ _ d x
    obtain ⟨off₂, h2, heq2⟩ := S.embedImpV_lt_stride 0 _ ⟨k.1, hkp⟩ _ d y
    exact ⟨by dsimp only; rw [heq1, zero_mul, zero_add]; exact h1,
      by dsimp only; rw [heq2, zero_mul, zero_add]; exact h2⟩
  · obtain ⟨off₁, h1, heq1⟩ := S.embedImpU_lt_stride 0 _ ⟨k.1, hkp⟩ _ d x
    obtain ⟨off₂, h2, heq2⟩ := S.embedImpU_lt_stride 0 _ ⟨k.1, hkp⟩ _ d y
    exact ⟨by dsimp only; rw [heq1, zero_mul, zero_add]; exact h1,
      by dsimp only; rw [heq2, zero_mul, zero_add]; exact h2⟩

private lemma nodup_filterMap_inj {α β : Type*} {l : List α} (hl : l.Nodup)
    {f : α → Option β} {k : β → ℕ}
    (hinj : ∀ a₁ ∈ l, ∀ a₂ ∈ l, ∀ b₁ b₂,
      f a₁ = some b₁ → f a₂ = some b₂ → k b₁ = k b₂ → a₁ = a₂) :
    ((l.filterMap f).map k).Nodup := by
  induction l with
  | nil => simp
  | cons a tl ih =>
      rw [List.nodup_cons] at hl
      have ih' := ih hl.2 fun x hx y hy b₁ b₂ h1 h2 hk ↦
        hinj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) b₁ b₂ h1 h2 hk
      rw [List.filterMap_cons]
      rcases hf : f a with _ | b
      · exact ih'
      · simp only [List.map_cons, List.nodup_cons]
        refine ⟨fun hmem ↦ ?_, ih'⟩
        obtain ⟨b', hb', hkb⟩ := List.mem_map.mp hmem
        obtain ⟨a', ha', hf'⟩ := List.mem_filterMap.mp hb'
        have heq := hinj a List.mem_cons_self a' (List.mem_cons_of_mem _ ha') b b' hf hf' hkb.symm
        exact hl.1 (heq ▸ ha')

theorem iterPre_slot_lt_stride (c : Constraint (List (List ℕ)) ℕ) (j : ℕ)
    {p : ℕ × V} (hp : p ∈ S.iterPre c j) :
    ∃ off < S.stride, p.1 = j * S.stride + off := by
  simp only [iterPre, List.mem_append, List.mem_filterMap, List.mem_finRange, true_and,
    Option.map_eq_some_iff, List.mem_flatMap] at hp
  rcases hp with ⟨u, _, _, rfl⟩ | ⟨s, k, d, hv | hu⟩
  · exact ⟨u.1, lt_trans u.isLt ((S.nOr_lt_maxOr _).trans_le (Nat.le_add_right _ _)), rfl⟩
  · split_ifs at hv
    · simp only [List.mem_filterMap, List.mem_finRange, true_and, Option.map_eq_some_iff] at hv
      obtain ⟨u, _, _, rfl⟩ := hv
      exact ⟨S.intVOff (S.tripleIdx s k d) u.1,
        S.intVOff_lt_stride _ (lt_trans u.isLt (S.nIntV_lt_maxIntV d)), rfl⟩
    · cases hv
  · split_ifs at hu
    · simp only [List.mem_filterMap, List.mem_finRange, true_and, Option.map_eq_some_iff] at hu
      obtain ⟨u, _, _, rfl⟩ := hu
      exact ⟨S.intUOff (S.tripleIdx s k d) u.1,
        S.intUOff_lt_stride _ (lt_trans u.isLt (S.nIntU_lt_maxIntU d)), rfl⟩
    · cases hu

theorem nodup_iterPre_fst (c : Constraint (List (List ℕ)) ℕ) (j : ℕ) :
    ((S.iterPre c j).map Prod.fst).Nodup := by
  dsimp only [iterPre]
  set p := S.pFinOf c
  rw [List.map_append, List.nodup_append]
  have hor_nd : (((List.finRange (S.nOr p)).filterMap fun u ↦
      ((S.orGad p).precolor (S.eOr p u)).map fun col ↦ (j * S.stride + u.1, col)).map
      Prod.fst).Nodup := by
    refine nodup_filterMap_inj (List.nodup_finRange _) fun u₁ _ u₂ _ b₁ b₂ h1 h2 hk ↦ ?_
    simp only [Option.map_eq_some_iff] at h1 h2
    obtain ⟨_, _, rfl⟩ := h1
    obtain ⟨_, _, rfl⟩ := h2
    dsimp at hk
    exact Fin.ext (by omega)
  let decodeImp (off : ℕ) : ℕ × Bool × ℕ :=
    let rel := off - S.maxOr
    let t := rel / S.blockCap
    let r := rel % S.blockCap
    if r < 2 + S.maxIntV then (t, false, r - 2)
    else (t, true, r - 2 - S.maxIntV)
  have hdec_V : ∀ (t : Fin S.numTriples) (d : Fin S.rI) (u : Fin (S.nIntV d)),
      decodeImp (S.intVOff t u.1) = (t.1, false, u.1) := by
    intro t d u
    have hu_lt : u.1 < S.maxIntV := lt_trans u.isLt (S.nIntV_lt_maxIntV d)
    have hbc_pos : 0 < S.blockCap := by dsimp [blockCap]; omega
    have hr_lt : 2 + u.1 < S.blockCap := by dsimp [blockCap]; omega
    dsimp only [decodeImp, intVOff]
    have hsub : S.maxOr + t.1 * S.blockCap + 2 + u.1 - S.maxOr =
        t.1 * S.blockCap + (2 + u.1) := by omega
    rw [hsub]
    have hdiv : (t.1 * S.blockCap + (2 + u.1)) / S.blockCap = t.1 := by
      rw [mul_comm t.1 _, Nat.mul_add_div hbc_pos, Nat.div_eq_of_lt hr_lt, add_zero]
    have hmod : (t.1 * S.blockCap + (2 + u.1)) % S.blockCap = 2 + u.1 := by
      rw [mul_comm t.1 _, Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]
    have hlt_v : 2 + u.1 < 2 + S.maxIntV := by omega
    simp only [hdiv, hmod, hlt_v, ↓reduceIte]
    congr 2; omega
  have hdec_U : ∀ (t : Fin S.numTriples) (d : Fin S.rI) (u : Fin (S.nIntU d)),
      decodeImp (S.intUOff t u.1) = (t.1, true, u.1) := by
    intro t d u
    have hu_lt : u.1 < S.maxIntU := lt_trans u.isLt (S.nIntU_lt_maxIntU d)
    have hbc_pos : 0 < S.blockCap := by dsimp [blockCap]; omega
    have hr_lt : 2 + S.maxIntV + u.1 < S.blockCap := by dsimp [blockCap]; omega
    dsimp only [decodeImp, intUOff]
    have hsub : S.maxOr + t.1 * S.blockCap + 2 + S.maxIntV + u.1 - S.maxOr =
        t.1 * S.blockCap + (2 + S.maxIntV + u.1) := by omega
    rw [hsub]
    have hdiv : (t.1 * S.blockCap + (2 + S.maxIntV + u.1)) / S.blockCap = t.1 := by
      rw [mul_comm t.1 _, Nat.mul_add_div hbc_pos, Nat.div_eq_of_lt hr_lt, add_zero]
    have hmod : (t.1 * S.blockCap + (2 + S.maxIntV + u.1)) % S.blockCap =
        2 + S.maxIntV + u.1 := by
      rw [mul_comm t.1 _, Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]
    have hnl_v : ¬ 2 + S.maxIntV + u.1 < 2 + S.maxIntV := by omega
    simp only [hdiv, hmod, hnl_v, ↓reduceIte]
    congr 2; omega
  have himp_mem : ∀ {s : Fin q} {k : Fin (S.B ^ q)} {d : Fin S.rI} {x : ℕ},
      x ∈ ((if k.1 < p.1 && S.activeV c s k d then
            (List.finRange (S.nIntV d)).filterMap fun u ↦
              ((S.impV d).precolor (S.eIntV d u).1).map fun col ↦
                (j * S.stride + S.intVOff (S.tripleIdx s k d) u.1, col)
          else []) ++
          (if k.1 < p.1 && S.activeU c s k d then
            (List.finRange (S.nIntU d)).filterMap fun u ↦
              ((S.impU d).precolor (S.eIntU d u).1).map fun col ↦
                (j * S.stride + S.intUOff (S.tripleIdx s k d) u.1, col)
          else [])).map Prod.fst →
      ∃ off, S.maxOr ≤ off ∧ off < S.stride ∧ x = j * S.stride + off ∧
        (decodeImp off).1 = (S.tripleIdx s k d).1 := by
    intro s k d x hx
    rw [List.map_append, List.mem_append] at hx
    rcases hx with hv | hu
    · split_ifs at hv
      · simp only [List.mem_map, List.mem_filterMap, List.mem_finRange, true_and,
          Option.map_eq_some_iff] at hv
        obtain ⟨_, ⟨u, _, _, rfl⟩, rfl⟩ := hv
        refine ⟨S.intVOff (S.tripleIdx s k d) u.1, by dsimp [intVOff]; omega,
          S.intVOff_lt_stride _ (lt_trans u.isLt (S.nIntV_lt_maxIntV d)), rfl, ?_⟩
        rw [hdec_V]
      · cases hv
    · split_ifs at hu
      · simp only [List.mem_map, List.mem_filterMap, List.mem_finRange, true_and,
          Option.map_eq_some_iff] at hu
        obtain ⟨_, ⟨u, _, _, rfl⟩, rfl⟩ := hu
        refine ⟨S.intUOff (S.tripleIdx s k d) u.1, by dsimp [intUOff]; omega,
          S.intUOff_lt_stride _ (lt_trans u.isLt (S.nIntU_lt_maxIntU d)), rfl, ?_⟩
        rw [hdec_U]
      · cases hu
  have htriple_eq : ∀ {s₁ s₂ : Fin q} {k₁ k₂ : Fin (S.B ^ q)} {d₁ d₂ : Fin S.rI} {x : ℕ},
      x ∈ ((if k₁.1 < p.1 && S.activeV c s₁ k₁ d₁ then
            (List.finRange (S.nIntV d₁)).filterMap fun u ↦
              ((S.impV d₁).precolor (S.eIntV d₁ u).1).map fun col ↦
                (j * S.stride + S.intVOff (S.tripleIdx s₁ k₁ d₁) u.1, col)
          else []) ++
          (if k₁.1 < p.1 && S.activeU c s₁ k₁ d₁ then
            (List.finRange (S.nIntU d₁)).filterMap fun u ↦
              ((S.impU d₁).precolor (S.eIntU d₁ u).1).map fun col ↦
                (j * S.stride + S.intUOff (S.tripleIdx s₁ k₁ d₁) u.1, col)
          else [])).map Prod.fst →
      x ∈ ((if k₂.1 < p.1 && S.activeV c s₂ k₂ d₂ then
            (List.finRange (S.nIntV d₂)).filterMap fun u ↦
              ((S.impV d₂).precolor (S.eIntV d₂ u).1).map fun col ↦
                (j * S.stride + S.intVOff (S.tripleIdx s₂ k₂ d₂) u.1, col)
          else []) ++
          (if k₂.1 < p.1 && S.activeU c s₂ k₂ d₂ then
            (List.finRange (S.nIntU d₂)).filterMap fun u ↦
              ((S.impU d₂).precolor (S.eIntU d₂ u).1).map fun col ↦
                (j * S.stride + S.intUOff (S.tripleIdx s₂ k₂ d₂) u.1, col)
          else [])).map Prod.fst →
      s₁ = s₂ ∧ k₁ = k₂ ∧ d₁ = d₂ := by
    intro s₁ s₂ k₁ k₂ d₁ d₂ x h1 h2
    obtain ⟨off₁, _, _, rfl, hd1⟩ := himp_mem h1
    obtain ⟨off₂, _, _, hEq, hd2⟩ := himp_mem h2
    have hoff : off₁ = off₂ := by omega
    rw [hoff, hd2] at hd1
    exact S.tripleIdx_inj (Fin.ext hd1.symm)
  refine ⟨hor_nd, ?_, ?_⟩
  · rw [List.map_flatMap, List.nodup_flatMap]
    refine ⟨fun s _ ↦ ?_, (List.nodup_finRange q).pairwise_of_forall_ne
      fun s₁ _ s₂ _ hne x h1 h2 ↦ ?_⟩
    · rw [List.map_flatMap, List.nodup_flatMap]
      refine ⟨fun k _ ↦ ?_, (List.nodup_finRange _).pairwise_of_forall_ne
        fun k₁ _ k₂ _ hne x h1 h2 ↦ ?_⟩
      · rw [List.map_flatMap, List.nodup_flatMap]
        refine ⟨fun d _ ↦ ?_, (List.nodup_finRange _).pairwise_of_forall_ne
          fun d₁ _ d₂ _ hne x h1 h2 ↦ (hne (htriple_eq h1 h2).2.2).elim⟩
        rw [List.map_append, List.nodup_append]
        refine ⟨?_, ?_, fun x₁ h1 x₂ h2 ↦ ?_⟩
        · split_ifs
          · refine nodup_filterMap_inj (List.nodup_finRange _) fun u₁ _ u₂ _ b₁ b₂ g1 g2 hk ↦ ?_
            simp only [Option.map_eq_some_iff] at g1 g2
            obtain ⟨_, _, rfl⟩ := g1; obtain ⟨_, _, rfl⟩ := g2
            dsimp [intVOff] at hk; exact Fin.ext (by omega)
          · simp
        · split_ifs
          · refine nodup_filterMap_inj (List.nodup_finRange _) fun u₁ _ u₂ _ b₁ b₂ g1 g2 hk ↦ ?_
            simp only [Option.map_eq_some_iff] at g1 g2
            obtain ⟨_, _, rfl⟩ := g1; obtain ⟨_, _, rfl⟩ := g2
            dsimp [intUOff] at hk; exact Fin.ext (by omega)
          · simp
        · split_ifs at h1 h2
          · obtain ⟨p₁, hp₁, rfl⟩ := List.mem_map.mp h1
            obtain ⟨p₂, hp₂, rfl⟩ := List.mem_map.mp h2
            simp only [List.mem_filterMap, List.mem_finRange, true_and,
              Option.map_eq_some_iff] at hp₁ hp₂
            obtain ⟨u₁, _, _, rfl⟩ := hp₁
            obtain ⟨u₂, _, _, rfl⟩ := hp₂
            have hu1 : u₁.1 < S.maxIntV := lt_trans u₁.isLt (S.nIntV_lt_maxIntV d)
            dsimp [intVOff, intUOff]
            omega
          all_goals first | cases h1 | cases h2
      · dsimp only at h1 h2
        rw [List.map_flatMap, List.mem_flatMap] at h1 h2
        obtain ⟨d₁, _, hd1⟩ := h1; obtain ⟨d₂, _, hd2⟩ := h2
        exact hne (htriple_eq hd1 hd2).2.1
    · dsimp only at h1 h2
      simp only [List.map_flatMap, List.mem_flatMap, List.mem_finRange, true_and] at h1 h2
      obtain ⟨k₁, d₁, hd1⟩ := h1; obtain ⟨k₂, d₂, hd2⟩ := h2
      exact hne (htriple_eq hd1 hd2).1
  · intro x₁ hx_or x₂ hx_imp
    obtain ⟨p₁, hp₁, rfl⟩ := List.mem_map.mp hx_or
    simp only [List.mem_filterMap, List.mem_finRange, true_and, Option.map_eq_some_iff] at hp₁
    obtain ⟨u, _, _, rfl⟩ := hp₁
    simp only [List.map_flatMap, List.mem_flatMap, List.mem_finRange, true_and] at hx_imp
    obtain ⟨s, k, d, hmem⟩ := hx_imp
    obtain ⟨off, hge, _, hEq, _⟩ := himp_mem hmem
    have hu_lt : u.1 < S.maxOr := lt_trans u.isLt (S.nOr_lt_maxOr p)
    dsimp
    omega

theorem nodup_buildMainHomExt_precolor_fst (φ' : CSP (List (List ℕ)) ℕ) :
    ((S.buildMainHomExt φ').precolor.map Prod.fst).Nodup := by
  dsimp only [buildMainHomExt]
  rw [List.map_flatMap, List.nodup_flatMap]
  refine ⟨fun j _ ↦ S.nodup_iterPre_fst _ j,
    List.nodup_range.pairwise_of_forall_ne fun j₁ _ j₂ _ hne x h1 h2 ↦ ?_⟩
  rw [List.mem_map] at h1 h2
  obtain ⟨p₁, hp₁, rfl⟩ := h1
  obtain ⟨p₂, hp₂, heq⟩ := h2
  obtain ⟨off₁, hlt₁, hEq₁⟩ := S.iterPre_slot_lt_stride _ j₁ hp₁
  obtain ⟨off₂, hlt₂, hEq₂⟩ := S.iterPre_slot_lt_stride _ j₂ hp₂
  have hstr := S.stride_pos
  have hj1 : (j₁ * S.stride + off₁) / S.stride = j₁ := by
    rw [mul_comm j₁ _, Nat.mul_add_div hstr, Nat.div_eq_of_lt hlt₁, add_zero]
  have hj2 : (j₂ * S.stride + off₂) / S.stride = j₂ := by
    rw [mul_comm j₂ _, Nat.mul_add_div hstr, Nat.div_eq_of_lt hlt₂, add_zero]
  apply hne
  rw [← hj1, ← hEq₁, ← heq, hEq₂, hj2]

private lemma flatMap_nodup_beq_fin {α : Type*} {N : ℕ} (p : Fin N) (f : Fin N → List α) :
    ((List.finRange N).flatMap fun p₀ ↦ if p.1 == p₀.1 then f p₀ else []) = f p := by
  have hgen : ∀ (l : List (Fin N)), l.Nodup →
      (l.flatMap fun p₀ ↦ if p.1 == p₀.1 then f p₀ else []) =
        if p ∈ l then f p else [] := by
    intro l hl
    induction l with
    | nil => simp
    | cons hd tl ih =>
        rw [List.nodup_cons] at hl
        simp only [List.flatMap_cons, List.mem_cons, ih hl.2]
        by_cases h : p = hd
        · subst h; simp [hl.1]
        · simp [h, beq_false_of_ne fun hv ↦ h (Fin.ext hv)]
  rw [hgen (List.finRange N) (List.nodup_finRange N), ite_eq_left (List.mem_finRange p)]

private lemma tupleEntry_raw_lt (c : Constraint (List (List ℕ)) ℕ) (k s : ℕ) :
    (((satTuples S.B c).getD k []).getD s 0) < S.B := by
  have hB0 : 0 < S.B := by have := S.hB; omega
  by_cases hk : k < (satTuples S.B c).length
  · have hmem := mem_satTuples_iff.mp (List.getElem_mem hk)
    have hgetk : (satTuples S.B c).getD k [] = (satTuples S.B c)[k] := by
      simp [List.getD_eq_getElem?_getD, hk]
    rw [hgetk]
    by_cases hs : s < (satTuples S.B c)[k].length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs, Option.getD_some]
      exact hmem.1.2 _ (List.getElem_mem hs)
    · simp [List.getD_eq_getElem?_getD, hs, hB0]
  · simp [List.getD_eq_getElem?_getD, hk, hB0]

private lemma decide_sig_eq_any (c : Constraint (List (List ℕ)) ℕ) (k s : ℕ)
    (P : Fin S.B → Bool) :
    P (S.tupleEntry c k s) =
      (List.finRange S.B).any fun y ↦
        ((((satTuples S.B c).getD k []).getD s 0) == y.1) && P y := by
  have hlt := S.tupleEntry_raw_lt c k s
  have hent : S.tupleEntry c k s = ⟨((satTuples S.B c).getD k []).getD s 0, hlt⟩ :=
    Fin.ext (Nat.mod_eq_of_lt hlt)
  rw [hent, Bool.eq_iff_iff, List.any_eq_true]
  exact ⟨fun hP ↦ ⟨⟨_, hlt⟩, List.mem_finRange _,
      by rw [Bool.and_eq_true]; exact ⟨beq_self_eq_true _, hP⟩⟩,
    fun ⟨y, _, hy⟩ ↦ by
      rw [Bool.and_eq_true, beq_iff_eq] at hy
      exact (Fin.ext hy.1.symm : y = ⟨_, hlt⟩) ▸ hy.2⟩

/-- Bounded-table boolean guard equivalent to `activeV` when `c.scope.length ≤ q`. -/
@[expose]
noncomputable def actVB (s : Fin q) (k : Fin (S.B ^ q)) (d : Fin S.rI)
    (c : Constraint (List (List ℕ)) ℕ) : Bool :=
  let xc := clauseVars c
  let st := satTuplesBounded S.B q c
  let p := st.length
  decide (s.1 < xc.length) && decide (k.1 < p) && decide (p ≤ S.B ^ q) &&
    (List.finRange S.B).any fun y ↦
      (((st.getD k.1 []).getD s.1 0) == y.1) &&
        @decide (S.eI d ∈ (S.sigEquiv y).1) (Classical.propDecidable _)

/-- Bounded-table boolean guard equivalent to `activeU` when `c.scope.length ≤ q`. -/
@[expose]
noncomputable def actUB (s : Fin q) (k : Fin (S.B ^ q)) (d : Fin S.rI)
    (c : Constraint (List (List ℕ)) ℕ) : Bool :=
  let xc := clauseVars c
  let st := satTuplesBounded S.B q c
  let p := st.length
  decide (s.1 < xc.length) && decide (k.1 < p) && decide (p ≤ S.B ^ q) &&
    (List.finRange S.B).any fun y ↦
      (((st.getD k.1 []).getD s.1 0) == y.1) &&
        @decide (S.eI d ∈ sigSet S.Hi (S.sigEquiv y).1) (Classical.propDecidable _)

theorem actVB_eq_activeV {c : Constraint (List (List ℕ)) ℕ} (hc : c.scope.length ≤ q)
    (s : Fin q) (k : Fin (S.B ^ q)) (d : Fin S.rI) :
    S.actVB s k d c = S.activeV c s k d := by
  dsimp only [actVB, activeV]
  rw [satTuplesBounded_eq_satTuples hc,
    ← S.decide_sig_eq_any c k.1 s.1
      (fun y ↦ @decide (S.eI d ∈ (S.sigEquiv y).1) (Classical.propDecidable _))]

theorem actUB_eq_activeU {c : Constraint (List (List ℕ)) ℕ} (hc : c.scope.length ≤ q)
    (s : Fin q) (k : Fin (S.B ^ q)) (d : Fin S.rI) :
    S.actUB s k d c = S.activeU c s k d := by
  dsimp only [actUB, activeU]
  rw [satTuplesBounded_eq_satTuples hc,
    ← S.decide_sig_eq_any c k.1 s.1
      (fun y ↦ @decide (S.eI d ∈ sigSet S.Hi (S.sigEquiv y).1) (Classical.propDecidable _))]

/-- Bounded-table unshifted intra-iteration edge list matching `iterEdges c 0` for scopes `≤ q`. -/
@[expose]
noncomputable def iterEdges0B (c : Constraint (List (List ℕ)) ℕ) : List (ℕ × ℕ) :=
  let pVal := min (satTuplesBounded S.B q c).length (S.B ^ q)
  ((List.finRange (S.B ^ q + 1)).flatMap fun p₀ ↦
    if pVal == p₀.1 then
      (List.finRange (S.nOr p₀)).flatMap fun u₁ ↦
        (List.finRange (S.nOr p₀)).filterMap fun u₂ ↦
          if @decide ((S.orGad p₀).graph.Adj (S.eOr p₀ u₁) (S.eOr p₀ u₂))
            (Classical.propDecidable _) then
            some (0 * S.stride + u₁.1, 0 * S.stride + u₂.1)
          else none
    else []) ++
  ((List.finRange (S.B ^ q + 1)).flatMap fun p₀ ↦
    if pVal == p₀.1 then
      (List.finRange q).flatMap fun s ↦
        (List.finRange (S.B ^ q)).flatMap fun k ↦
          (List.finRange S.rI).flatMap fun d ↦
            let t := S.tripleIdx s k d
            (if hkp : k.1 < p₀.1 then
              if S.actVB s k d c then
                (List.finRange (S.nAllV d)).flatMap fun x ↦
                  (List.finRange (S.nAllV d)).filterMap fun y ↦
                    if @decide ((S.impV d).graph.Adj (S.eAllV d x) (S.eAllV d y))
                      (Classical.propDecidable _) then
                      some (S.embedImpV 0 p₀ ⟨k.1, hkp⟩ t d (S.eAllV d x),
                            S.embedImpV 0 p₀ ⟨k.1, hkp⟩ t d (S.eAllV d y))
                    else none
              else []
            else []) ++
            (if hkp : k.1 < p₀.1 then
              if S.actUB s k d c then
                (List.finRange (S.nAllU d)).flatMap fun x ↦
                  (List.finRange (S.nAllU d)).filterMap fun y ↦
                    if @decide ((S.impU d).graph.Adj (S.eAllU d x) (S.eAllU d y))
                      (Classical.propDecidable _) then
                      some (S.embedImpU 0 p₀ ⟨k.1, hkp⟩ t d (S.eAllU d x),
                            S.embedImpU 0 p₀ ⟨k.1, hkp⟩ t d (S.eAllU d y))
                    else none
              else []
            else [])
    else [])

theorem iterEdges0B_eq {c : Constraint (List (List ℕ)) ℕ} (hc : c.scope.length ≤ q) :
    S.iterEdges0B c = S.iterEdges c 0 := by
  dsimp only [iterEdges0B, iterEdges]
  have hp_eq : min (satTuplesBounded S.B q c).length (S.B ^ q) = (S.pFinOf c).1 := by
    dsimp [pFinOf]; rw [satTuplesBounded_eq_satTuples hc]
  simp only [hp_eq]
  rw [flatMap_nodup_beq_fin (S.pFinOf c), flatMap_nodup_beq_fin (S.pFinOf c)]
  congr 1
  refine List.flatMap_congr fun s _ ↦ List.flatMap_congr fun k _ ↦
    List.flatMap_congr fun d _ ↦ ?_
  rw [S.actVB_eq_activeV hc, S.actUB_eq_activeU hc]

/-- Bounded-table unshifted intra-iteration precolorings matching `iterPre c 0` for scopes `≤ q`.
-/
@[expose]
noncomputable def iterPre0B (c : Constraint (List (List ℕ)) ℕ) : List (ℕ × V) :=
  let pVal := min (satTuplesBounded S.B q c).length (S.B ^ q)
  ((List.finRange (S.B ^ q + 1)).flatMap fun p₀ ↦
    if pVal == p₀.1 then
      (List.finRange (S.nOr p₀)).filterMap fun u ↦
        ((S.orGad p₀).precolor (S.eOr p₀ u)).map fun col ↦ (0 * S.stride + u.1, col)
    else []) ++
  ((List.finRange (S.B ^ q + 1)).flatMap fun p₀ ↦
    if pVal == p₀.1 then
      (List.finRange q).flatMap fun s ↦
        (List.finRange (S.B ^ q)).flatMap fun k ↦
          (List.finRange S.rI).flatMap fun d ↦
            let t := S.tripleIdx s k d
            (if k.1 < p₀.1 && S.actVB s k d c then
              (List.finRange (S.nIntV d)).filterMap fun u ↦
                ((S.impV d).precolor (S.eIntV d u).1).map fun col ↦
                  (0 * S.stride + S.intVOff t u.1, col)
            else []) ++
            (if k.1 < p₀.1 && S.actUB s k d c then
              (List.finRange (S.nIntU d)).filterMap fun u ↦
                ((S.impU d).precolor (S.eIntU d u).1).map fun col ↦
                  (0 * S.stride + S.intUOff t u.1, col)
            else [])
    else [])

theorem iterPre0B_eq {c : Constraint (List (List ℕ)) ℕ} (hc : c.scope.length ≤ q) :
    S.iterPre0B c = S.iterPre c 0 := by
  dsimp only [iterPre0B, iterPre]
  have hp_eq : min (satTuplesBounded S.B q c).length (S.B ^ q) = (S.pFinOf c).1 := by
    dsimp [pFinOf]; rw [satTuplesBounded_eq_satTuples hc]
  simp only [hp_eq]
  rw [flatMap_nodup_beq_fin (S.pFinOf c), flatMap_nodup_beq_fin (S.pFinOf c)]
  congr 1
  refine List.flatMap_congr fun s _ ↦ List.flatMap_congr fun k _ ↦
    List.flatMap_congr fun d _ ↦ ?_
  rw [S.actVB_eq_activeV hc, S.actUB_eq_activeU hc]

/-- Bounded-table cross-iteration edge list matching `crossEdges` when all scopes have length `≤ q`.
-/
@[expose]
noncomputable def crossEdgesB (φ' : CSP (List (List ℕ)) ℕ) (L : ℕ) : List (ℕ × ℕ) :=
  (List.range L).flatMap fun j₁ ↦
    (List.range L).flatMap fun j₂ ↦
      if decide (j₁ < j₂) then
        let c₁ := φ'.getD (j₁ % φ'.length) ⟨[], []⟩
        let c₂ := φ'.getD (j₂ % φ'.length) ⟨[], []⟩
        (List.finRange q).flatMap fun s₁ ↦
          (List.finRange (S.B ^ q)).flatMap fun k₁ ↦
            (List.finRange S.rI).flatMap fun d₁ ↦
              if S.actVB s₁ k₁ d₁ c₁ then
                (List.finRange q).flatMap fun s₂ ↦
                  (List.finRange (S.B ^ q)).flatMap fun k₂ ↦
                    (List.finRange S.rI).flatMap fun d₂ ↦
                      if S.actUB s₂ k₂ d₂ c₂ &&
                          ((clauseVars c₁).getD s₁.1 0 == (clauseVars c₂).getD s₂.1 0) then
                        [(j₁ * S.stride + S.vOff (S.tripleIdx s₁ k₁ d₁),
                          j₂ * S.stride + S.uOff (S.tripleIdx s₂ k₂ d₂))]
                      else []
              else []
      else []

private lemma filterMap_ite_eq_flatMap {α β : Type*} (l : List α) (p : α → Bool) (f : α → β) :
    (l.filterMap fun x ↦ if p x then some (f x) else none) =
      l.flatMap fun x ↦ if p x then [f x] else [] := by
  induction l with
  | nil => rfl
  | cons a tl ih => simp only [List.filterMap_cons, List.flatMap_cons, ih]; cases p a <;> rfl

private lemma getD_scope_length_le {φ' : CSP (List (List ℕ)) ℕ}
    (hall : ∀ c ∈ φ', c.scope.length ≤ q) (idx : ℕ) :
    (φ'.getD idx ⟨[], []⟩).scope.length ≤ q := by
  by_cases hlt : idx < φ'.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    exact hall _ (List.getElem_mem hlt)
  · simp [List.getD_eq_getElem?_getD, hlt]

theorem crossEdgesB_eq {φ' : CSP (List (List ℕ)) ℕ}
    (hall : ∀ c ∈ φ', c.scope.length ≤ q) (L : ℕ) :
    S.crossEdgesB φ' L = S.crossEdges φ' L := by
  dsimp only [crossEdgesB, crossEdges]
  refine List.flatMap_congr fun j₁ _ ↦ List.flatMap_congr fun j₂ _ ↦ ?_
  by_cases h12 : j₁ < j₂
  · simp only [h12, decide_true, ↓reduceIte]
    have hc1 := getD_scope_length_le (q := q) hall (j₁ % φ'.length)
    have hc2 := getD_scope_length_le (q := q) hall (j₂ % φ'.length)
    refine List.flatMap_congr fun s₁ _ ↦ List.flatMap_congr fun k₁ _ ↦
      List.flatMap_congr fun d₁ _ ↦ ?_
    rw [S.actVB_eq_activeV hc1]
    split_ifs
    · refine List.flatMap_congr fun s₂ _ ↦ List.flatMap_congr fun k₂ _ ↦ ?_
      rw [filterMap_ite_eq_flatMap]
      refine List.flatMap_congr fun d₂ _ ↦ ?_
      rw [S.actUB_eq_activeU hc2]
    · rfl
  · simp [h12]

/-- Bounded-table main-branch construction matching `buildMainHomExt` for scopes `≤ q`. -/
@[expose]
noncomputable def buildMainHomExtB (φ' : CSP (List (List ℕ)) ℕ) : HomExtInst V :=
  let m := φ'.length
  let n := φ'.distinctVars.length
  let L := m * (n * S.rI + 1)
  { graph :=
      { vertices := List.range (L * S.stride)
        edges :=
          ((List.range L).flatMap fun j ↦
            (S.iterEdges0B (φ'.getD (j % m) ⟨[], []⟩)).map fun e ↦
              (j * S.stride + e.1, j * S.stride + e.2)) ++
            S.crossEdgesB φ' L }
    precolor :=
      (List.range L).flatMap fun j ↦
        (S.iterPre0B (φ'.getD (j % m) ⟨[], []⟩)).map fun p ↦
          (j * S.stride + p.1, p.2) }

theorem buildMainHomExtB_eq {φ' : CSP (List (List ℕ)) ℕ}
    (hall : ∀ c ∈ φ', c.scope.length ≤ q) :
    S.buildMainHomExtB φ' = S.buildMainHomExt φ' := by
  have hn : φ'.distinctVars.length = φ'.numVars := CSP.length_distinctVars φ'
  dsimp only [buildMainHomExtB, buildMainHomExt]
  simp only [hn, S.crossEdgesB_eq hall]
  congr 1
  · congr 1
    congr 1
    refine List.flatMap_congr fun j _ ↦ ?_
    rw [S.iterEdges0B_eq (getD_scope_length_le hall _), ← S.iterEdges_eq_map_zero]
  · refine List.flatMap_congr fun j _ ↦ ?_
    rw [S.iterPre0B_eq (getD_scope_length_le hall _), ← S.iterPre_eq_map_zero]

end Layout

end RedSetup

theorem partialMap_eq_some_iff_of_nodup {W : Type} {inst : HomExtInst W}
    (hnd : (inst.precolor.map Prod.fst).Nodup)
    (v : {u // u ∈ inst.graph.vertices}) (w : W) :
    inst.partialMap v = some w ↔ (v.1, w) ∈ inst.precolor := by
  rw [HomExtInst.partialMap_apply, Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨u, c⟩, hfind, rfl⟩
    have hmem := List.mem_of_find?_eq_some hfind
    have hp := List.find?_some (p := fun p : ℕ × W ↦ p.1 == v.1) hfind
    have heq : u = v.1 := beq_iff_eq.mp hp
    rwa [heq] at hmem
  · intro hmem
    suffices h : ∀ l : List (ℕ × W), (l.map Prod.fst).Nodup → (v.1, w) ∈ l →
        l.find? (fun p ↦ p.1 == v.1) = some (v.1, w) from
      ⟨(v.1, w), h inst.precolor hnd hmem, rfl⟩
    intro l
    induction l with
    | nil => intro _ hm; cases hm
    | cons hd tl ih =>
        intro hnd_l hm
        rw [List.map_cons, List.nodup_cons] at hnd_l
        rw [List.find?_cons]
        rcases List.mem_cons.mp hm with rfl | htl
        · simp
        · have hne : hd.1 ≠ v.1 := fun heq ↦
            hnd_l.1 (heq ▸ List.mem_map_of_mem (f := Prod.fst) htl)
          simp only [beq_false_of_ne hne]
          exact ih hnd_l.2 htl

end Papers.arxiv_2210_06845
