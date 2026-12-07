/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiale Cheng, Nan Liu, Wei Kang, "On the
   Asymptotic Capacity of Information Theoretical Privacy-preserving Epidemiological Data
   Collection", arXiv:2212.05914, https://arxiv.org/abs/2212.05914, DOI:
   https://doi.org/10.3390/e25040625. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_05914.Achievability
public import Papers.arxiv_2212_05914.BaseChange
public import Papers.arxiv_2212_05914.Converse

import Mathlib.FieldTheory.Finite.Extension


/-!
# Multi-Round Cross Subspace Alignment Achievability and Operational Capacity Lower Bound

This module lifts the single-block Section V Cross Subspace Alignment (CSA) scheme from
`Papers.«arxiv-2212.05914».Achievability` (block length $L_0 = N - E - 1$) to $t$ independent
parallel rounds of total message length $L = t \cdot L_0 \to \infty$ (Section III, line 246),
proves existence of valid CSA evaluation nodes and poles over any sufficiently large finite field
$F$ ($|F| \ge 2 N - E - 1$), handles both $E \ge 1$ and $E = 0$, lifts achievable schemes across
finite field extensions $F' / F$ to remove field-size restrictions over small fields $F$, and
establishes operational $\epsilon$-error achievability of $\frac{N - E - 1}{N}$ and the capacity
lower bound $\frac{N - E - 1}{N} \le C_F(K, N, E)$ for all $E + 1 < N$.

## Main declarations

* `Papers.«arxiv-2212.05914».exists_csa_nodes_and_poles`: existence of $N$ distinct server nodes
  $\alpha_n$ and $N - E - 1$ distinct poles $\iota_l$ with $\alpha_n + \iota_l \ne 0$ whenever
  $|F| \ge N + (N - E - 1)$.
* `Papers.«arxiv-2212.05914».csaMultiRoundSampleSpace`,
  `Papers.«arxiv-2212.05914».csaMultiRoundMeasure`,
  `Papers.«arxiv-2212.05914».csaMultiRoundScheme`:
  $t$-round independent product CSA `EpidemiologicalScheme` of message length $L = t \cdot L_0$.
* `Papers.«arxiv-2212.05914».csaMultiRoundScheme_maxDecodingErrorProb_eq_zero`,
  `Papers.«arxiv-2212.05914».le_csaMultiRoundScheme_commRate`:
  zero worst-case decoding error probability ($P_e = 0$) and communication rate
  $R(\mathbf{f}) \ge \frac{L_0}{L_0 + E + 1}$ for every $t \ge 1$ and $\mathbf{f} \ne 0$.
* `Papers.«arxiv-2212.05914».isAchievableRate_csa`,
  `Papers.«arxiv-2212.05914».le_capacity_of_lt`:
  operational achievability of $\frac{N - E - 1}{N}$ and the unconditional operational capacity
  lower bound $\frac{N - E - 1}{N} \le C_F(K, N, E)$ for any finite field $F$, $K \ge 1$, and
  $E + 1 < N$.

## Source correspondence

* Section III (line 246) and Section V (`main.tex`, lines 356–586):
  - Multi-round CSA repetition (`L_j = (j + 1) * (N - E - 1) → ∞`) -> `csaMultiRoundScheme`,
    `isAchievableRate_csa`, `le_capacity_of_lt`
  - Field-size condition for distinct $\alpha_n$ and $-\iota_l$ (line 361) ->
    `exists_csa_nodes_and_poles`
-/

noncomputable section

namespace Papers.arxiv_2212_05914

private structure ZeroUserUnit.{u} : Type u where
  mk ::

local instance instUniqueZeroUserUnit.{u} : Unique ZeroUserUnit.{u} where
  default := ⟨⟩
  uniq _ := rfl

local instance instFintypeZeroUserUnit.{u} : Fintype ZeroUserUnit.{u} :=
  ⟨{⟨⟩}, fun _ ↦ Finset.mem_singleton_self _⟩

local instance instMeasurableSpaceZeroUserUnit.{u} : MeasurableSpace ZeroUserUnit.{u} := ⊤

local instance instDiscreteMeasurableSpaceZeroUserUnit.{u} :
    DiscreteMeasurableSpace ZeroUserUnit.{u} := ⟨fun _ ↦ trivial⟩

local instance instMeasurableSingletonClassZeroUserUnit.{u} :
    MeasurableSingletonClass ZeroUserUnit.{u} := ⟨fun _ ↦ trivial⟩

public section

open scoped BigOperators ENNReal NNReal Matrix
open MeasureTheory ProbabilityTheory InformationTheory Finset Filter Topology

/-! ### 1. Existence of CSA Nodes and Poles over Sufficiently Large Finite Fields -/

section FieldNodes

/-- Over any finite field $F$ with $|F| \ge N + (N - E - 1)$, there exist $N$ distinct server
evaluation nodes $\alpha : \mathrm{Fin}\;N \to F$ and $N - E - 1$ distinct message poles
$\iota : \mathrm{Fin}\;(N - E - 1) \to F$ such that $\alpha_n + \iota_l \ne 0$ for all $n, l$
(Section V, line 361). -/
theorem exists_csa_nodes_and_poles {F : Type*} [Field F] [Fintype F]
    {N E : ℕ} (hq : N + (N - E - 1) ≤ Fintype.card F) :
    ∃ (α : Fin N → F) (ι : Fin (N - E - 1) → F),
      (∀ n l, α n + ι l ≠ 0) ∧ Function.Injective α ∧ Function.Injective ι := by
  let eF : Fin (Fintype.card F) ≃ F := (Fintype.equivFin F).symm
  let φ : Fin (N + (N - E - 1)) → F := fun i ↦ eF (Fin.castLE hq i)
  have hφ : Function.Injective φ := fun i j hij ↦
    Fin.castLE_injective hq (eF.injective hij)
  refine ⟨fun n ↦ φ (Fin.castAdd (N - E - 1) n), fun l ↦ -(φ (Fin.natAdd N l)), ?_, ?_, ?_⟩
  · intro n l hsum
    have heq : φ (Fin.castAdd (N - E - 1) n) = φ (Fin.natAdd N l) := eq_of_sub_eq_zero (by
      simpa [sub_eq_add_neg] using hsum)
    have hfin := congrArg Fin.val (hφ heq)
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hfin
    omega
  · intro n₁ n₂ h
    exact Fin.castAdd_injective N (N - E - 1) (hφ h)
  · intro l₁ l₂ h
    exact Fin.natAdd_injective (N - E - 1) N (hφ (neg_injective h))

end FieldNodes

/-! ### 2. Multi-Round CSA Product Scheme ($L = t \cdot L_0$) -/

section MultiRoundCSA

variable (F : Type*) [Field F] [Fintype F] [MeasurableSpace F] [MeasurableSingletonClass F]

/-- Equivalence flattening $t$ rounds of length-$L_0$ vectors into a single vector of length
$t \cdot L_0$. -/
private def packVec {L₀ t : ℕ} : (Fin t → Fin L₀ → F) ≃ (Fin (t * L₀) → F) where
  toFun y idx := y (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2
  invFun Y r l := Y (finProdFinEquiv (r, l))
  left_inv y := by funext r l; simp
  right_inv Y := by funext idx; exact congrArg Y (finProdFinEquiv.apply_symm_apply idx)

/-- Equivalence flattening $t$ rounds of $K$-user length-$L_0$ message matrices into a single
$K$-user message matrix of length $t \cdot L_0$. -/
private def packMsg {K L₀ t : ℕ} :
    (Fin t → Fin K → Fin L₀ → F) ≃ (Fin K → Fin (t * L₀) → F) where
  toFun w k idx := w (finProdFinEquiv.symm idx).1 k (finProdFinEquiv.symm idx).2
  invFun W r k l := W k (finProdFinEquiv (r, l))
  left_inv w := by funext r k l; simp
  right_inv W := by funext k idx; exact congrArg (W k) (finProdFinEquiv.apply_symm_apply idx)

omit [Fintype F] [MeasurableSpace F] [MeasurableSingletonClass F] in
private theorem linearCombMsg_packMsg {K L₀ t : ℕ} (f : Fin K → F)
    (w : Fin t → Fin K → Fin L₀ → F) :
    linearCombMsg f (packMsg F w) = packVec F (fun r ↦ linearCombMsg f (w r)) := by
  funext idx
  rfl

/-- Canonical sample space for $t$ independent parallel rounds of the CSA scheme:
$\Omega_t = (\Omega_{\mathrm{CSA}})^t$. -/
abbrev csaMultiRoundSampleSpace (K L₀ E t : ℕ) : Type _ :=
  Fin t → csaSampleSpace F K L₀ E

omit [Field F] [Fintype F] in
local instance instDiscreteMeasurableSpaceCsaMultiRound [Finite F] (K L₀ E t : ℕ) :
    DiscreteMeasurableSpace (csaMultiRoundSampleSpace F K L₀ E t) :=
  ⟨fun s ↦ s.toFinite.measurableSet⟩

/-- Canonical uniform probability measure on `csaMultiRoundSampleSpace F K L₀ E t`. -/
irreducible_def csaMultiRoundMeasure (K L₀ E t : ℕ) :
    Measure (csaMultiRoundSampleSpace F K L₀ E t) :=
  (PMF.uniformFintype (csaMultiRoundSampleSpace F K L₀ E t)).toMeasure

instance instIsProbabilityMeasureCsaMultiRoundMeasure (K L₀ E t : ℕ) :
    IsProbabilityMeasure (csaMultiRoundMeasure F K L₀ E t) := by
  rw [csaMultiRoundMeasure_def]
  exact PMF.toMeasure.isProbabilityMeasure _

private theorem csaMultiRound_msg_uniform {K L₀ E t : ℕ} :
    shannonEntropyRVReal (fun (ω : csaMultiRoundSampleSpace F K L₀ E t) ↦
        packMsg F (fun r ↦ (ω r).1)) (csaMultiRoundMeasure F K L₀ E t) =
      Real.log (Fintype.card (Fin K → Fin (t * L₀) → F)) := by
  let e : csaMultiRoundSampleSpace F K L₀ E t ≃
      (Fin K → Fin (t * L₀) → F) ×
        ((Fin t → Fin K → Fin L₀ → Fin E → F) × (Fin t → Fin L₀ → Fin K → F)) :=
    { toFun := fun ω ↦ (packMsg F (fun r ↦ (ω r).1), (fun r ↦ (ω r).2.1, fun r ↦ (ω r).2.2))
      invFun := fun p r ↦ ((packMsg F).symm p.1 r, p.2.1 r, p.2.2 r)
      left_inv := fun ω ↦ by
        funext r
        have h1 : (packMsg F).symm (packMsg F (fun r' ↦ (ω r').1)) r = (ω r).1 :=
          congrFun ((packMsg F).symm_apply_apply fun r' ↦ (ω r').1) r
        exact Prod.ext h1 rfl
      right_inv := fun ⟨W, z, z'⟩ ↦ by
        refine Prod.ext ?_ rfl
        exact (packMsg F).apply_symm_apply W }
  rw [csaMultiRoundMeasure_def]
  exact shannonEntropyRVReal_of_prod_equiv e fun _ ↦ rfl

private theorem csaMultiRound_user_privacy_servers {K N L₀ E t : ℕ} (hEN : E ≤ N)
    {α : Fin N → F} {ι : Fin L₀ → F} (hαι : ∀ n l, α n + ι l ≠ 0)
    (hα : Function.Injective α) (S : Finset (Fin N)) (hS : S.card ≤ E) :
    qaryMutualInfo F
      (fun (ω : csaMultiRoundSampleSpace F K L₀ E t) (p : Fin K × ↥S) (r : Fin t) ↦
        csaUpload α ι ((ω r).1 p.1) ((ω r).2.1 p.1) p.2.1)
      (fun ω ↦ packMsg F (fun r ↦ (ω r).1))
      (csaMultiRoundMeasure F K L₀ E t) = 0 := by
  classical
  obtain ⟨T, hST, hTcard⟩ := Finset.exists_superset_card_eq hS (by simpa using hEN)
  have hT_zero : qaryMutualInfo F
      (fun (ω : csaMultiRoundSampleSpace F K L₀ E t) (p : Fin K × ↥T) (r : Fin t) ↦
        csaUpload α ι ((ω r).1 p.1) ((ω r).2.1 p.1) p.2.1)
      (fun ω ↦ packMsg F (fun r ↦ (ω r).1))
      (csaMultiRoundMeasure F K L₀ E t) = 0 := by
    obtain ⟨e₁, he₁⟩ := exists_csa_server_reparam (F := F) (K := K) hαι hα T hTcard
    let e : csaMultiRoundSampleSpace F K L₀ E t ≃
        ((Fin K × ↥T → Fin t → Fin L₀ → F) × (Fin K → Fin (t * L₀) → F)) ×
          (Fin t → Fin L₀ → Fin K → F) :=
      { toFun := fun ω ↦
          ((fun p r ↦ (e₁ (ω r)).1.1 p, packMsg F (fun r ↦ (e₁ (ω r)).1.2)),
            fun r ↦ (e₁ (ω r)).2)
        invFun := fun q r ↦ e₁.symm ((fun p ↦ q.1.1 p r, (packMsg F).symm q.1.2 r), q.2 r)
        left_inv := fun ω ↦ by
          funext r
          dsimp only
          have h1 : (packMsg F).symm (packMsg F (fun r' ↦ (e₁ (ω r')).1.2)) r =
              (e₁ (ω r)).1.2 :=
            congrFun ((packMsg F).symm_apply_apply fun r' ↦ (e₁ (ω r')).1.2) r
          rw [h1]
          exact e₁.symm_apply_apply (ω r)
        right_inv := fun ⟨⟨d, W⟩, z'⟩ ↦ by
          have hstep : ∀ r, e₁ (e₁.symm ((fun p ↦ d p r, (packMsg F).symm W r), z' r)) =
              ((fun p ↦ d p r, (packMsg F).symm W r), z' r) := fun r ↦ e₁.apply_symm_apply _
          simp only [hstep, (packMsg F).apply_symm_apply] }
    rw [csaMultiRoundMeasure_def]
    refine qaryMutualInfo_eq_zero_of_prod_equiv F e fun ω ↦ ?_
    dsimp [e]
    refine Prod.ext ?_ ?_
    · funext p r; exact congrFun (congrArg (fun q ↦ q.1.1) (he₁ (ω r))) p
    · exact congrArg (packMsg F) (funext fun r ↦ congrArg (fun q ↦ q.1.2) (he₁ (ω r)))
  let DS := fun (ω : csaMultiRoundSampleSpace F K L₀ E t) (p : Fin K × ↥S) (r : Fin t) ↦
    csaUpload α ι ((ω r).1 p.1) ((ω r).2.1 p.1) p.2.1
  let DT := fun (ω : csaMultiRoundSampleSpace F K L₀ E t) (p : Fin K × ↥T) (r : Fin t) ↦
    csaUpload α ι ((ω r).1 p.1) ((ω r).2.1 p.1) p.2.1
  let W := fun (ω : csaMultiRoundSampleSpace F K L₀ E t) ↦ packMsg F (fun r ↦ (ω r).1)
  let proj : (Fin K × ↥T → Fin t → Fin L₀ → F) → (Fin K × ↥S → Fin t → Fin L₀ → F) :=
    fun d p ↦ d (p.1, ⟨p.2.1, hST p.2.2⟩)
  have hle1 : qaryCondEntropy F W DT (csaMultiRoundMeasure F K L₀ E t) ≤
      qaryCondEntropy F W DS (csaMultiRoundMeasure F K L₀ E t) :=
    qaryCondEntropy_le_comp_right F W DT proj (csaMultiRoundMeasure F K L₀ E t)
  linarith [qaryCondEntropy_le_qaryEntropy F W DS (csaMultiRoundMeasure F K L₀ E t),
    qaryMutualInfo_eq_sub_qaryCondEntropy F DT W (csaMultiRoundMeasure F K L₀ E t),
    qaryMutualInfo_eq_sub_qaryCondEntropy F W DT (csaMultiRoundMeasure F K L₀ E t),
    qaryEntropy_prod_eq_right F DT W (csaMultiRoundMeasure F K L₀ E t),
    qaryEntropy_prod_eq_left F DT W (csaMultiRoundMeasure F K L₀ E t),
    qaryMutualInfo_eq_sub_qaryCondEntropy F W DS (csaMultiRoundMeasure F K L₀ E t),
    qaryMutualInfo_eq_sub_qaryCondEntropy F DS W (csaMultiRoundMeasure F K L₀ E t),
    qaryEntropy_prod_eq_right F DS W (csaMultiRoundMeasure F K L₀ E t),
    qaryEntropy_prod_eq_left F DS W (csaMultiRoundMeasure F K L₀ E t)]

private theorem csaMultiRound_msg_noise_query_indep {K N L₀ E t : ℕ}
    (α : Fin N → F) (ι : Fin L₀ → F) (f : Fin K → F) :
    qaryMutualInfo F
      (fun (ω : csaMultiRoundSampleSpace F K L₀ E t) ↦
        (packMsg F (fun r ↦ (ω r).1), fun k r ↦ (ω r).2.1 k))
      (fun ω ↦ (fun n r ↦ csaQuery α ι f (ω r).2.2 n, fun r ↦ (ω r).2.2))
      (csaMultiRoundMeasure F K L₀ E t) = 0 := by
  let U := fun (ω : csaMultiRoundSampleSpace F K L₀ E t) ↦
    (packMsg F (fun r ↦ (ω r).1), fun k r ↦ (ω r).2.1 k)
  let Z' := fun (ω : csaMultiRoundSampleSpace F K L₀ E t) r ↦ (ω r).2.2
  let QAll := fun (ω : csaMultiRoundSampleSpace F K L₀ E t) n r ↦ csaQuery α ι f (ω r).2.2 n
  let e : csaMultiRoundSampleSpace F K L₀ E t ≃
      (((Fin K → Fin (t * L₀) → F) × (Fin K → Fin t → Fin L₀ → Fin E → F)) ×
        (Fin t → Fin L₀ → Fin K → F)) × Unit :=
    { toFun := fun ω ↦ ((U ω, Z' ω), ())
      invFun := fun p r ↦ ((packMsg F).symm p.1.1.1 r, fun k ↦ p.1.1.2 k r, p.1.2 r)
      left_inv := fun ω ↦ by
        funext r
        have h1 : (packMsg F).symm (packMsg F (fun r' ↦ (ω r').1)) r = (ω r).1 :=
          congrFun ((packMsg F).symm_apply_apply fun r' ↦ (ω r').1) r
        exact Prod.ext h1 rfl
      right_inv := fun ⟨⟨⟨W, z⟩, z'⟩, ()⟩ ↦ by
        refine Prod.ext (Prod.ext (Prod.ext ?_ rfl) rfl) rfl
        exact (packMsg F).apply_symm_apply W }
  have hUZ' : qaryMutualInfo F U Z' (csaMultiRoundMeasure F K L₀ E t) = 0 := by
    rw [csaMultiRoundMeasure_def]
    exact qaryMutualInfo_eq_zero_of_prod_equiv F e fun _ ↦ rfl
  let gQ : (Fin t → Fin L₀ → Fin K → F) → (Fin N → Fin t → Fin L₀ → Fin K → F) :=
    fun z' n r ↦ csaQuery α ι f (z' r) n
  have hQ_det : qaryCondEntropy F QAll Z' (csaMultiRoundMeasure F K L₀ E t) = 0 :=
    qaryCondEntropy_comp_self F gQ Z' (csaMultiRoundMeasure F K L₀ E t)
  linarith [qaryCondEntropy_add_det_right F (U := U) hQ_det,
    qaryMutualInfo_eq_sub_qaryCondEntropy F U (fun ω ↦ (QAll ω, Z' ω))
      (csaMultiRoundMeasure F K L₀ E t),
    qaryMutualInfo_eq_sub_qaryCondEntropy F U Z' (csaMultiRoundMeasure F K L₀ E t)]

private theorem csaMultiRound_user_privacy_collector {K N L₀ E t : ℕ} (hE : 1 ≤ E)
    (α : Fin N → F) (ι : Fin L₀ → F) (hαι : ∀ n l, α n + ι l ≠ 0) (f : Fin K → F) (hf : f ≠ 0) :
    qaryCondMutualInfo F
      (fun (ω : csaMultiRoundSampleSpace F K L₀ E t) ↦ packMsg F (fun r ↦ (ω r).1))
      (fun ω ↦ (fun n r ↦ csaAnswer α ι (ω r).1 (ω r).2.1 f (ω r).2.2 n,
        fun n r ↦ csaQuery α ι f (ω r).2.2 n, fun r ↦ (ω r).2.2))
      (linearCombMsgRV f (fun ω ↦ packMsg F (fun r ↦ (ω r).1)))
      (csaMultiRoundMeasure F K L₀ E t) = 0 := by
  obtain ⟨ZStar₁, e₁, gObs₁, he₁, hObs₁⟩ := exists_csa_collector_reparam (F := F) hE α ι hαι f hf
  let W := fun (ω : csaMultiRoundSampleSpace F K L₀ E t) ↦ packMsg F (fun r ↦ (ω r).1)
  let WF := linearCombMsgRV f W
  let V := fun (ω : csaMultiRoundSampleSpace F K L₀ E t) ↦
    (fun r ↦ ZStar₁ (ω r), fun r ↦ (ω r).2.2)
  let Obs := fun (ω : csaMultiRoundSampleSpace F K L₀ E t) ↦
    (fun n r ↦ csaAnswer α ι (ω r).1 (ω r).2.1 f (ω r).2.2 n,
      fun n r ↦ csaQuery α ι f (ω r).2.2 n, fun r ↦ (ω r).2.2)
  have hindep : qaryMutualInfo F W V (csaMultiRoundMeasure F K L₀ E t) = 0 := by
    let e : csaMultiRoundSampleSpace F K L₀ E t ≃
        ((Fin K → Fin (t * L₀) → F) ×
          ((Fin t → Fin K → Fin L₀ → Fin E → F) × (Fin t → Fin L₀ → Fin K → F))) × Unit :=
      { toFun := fun ω ↦
          ((packMsg F (fun r ↦ (e₁ (ω r)).1),
            (fun r ↦ (e₁ (ω r)).2.1, fun r ↦ (e₁ (ω r)).2.2)), ())
        invFun := fun p r ↦ e₁.symm ((packMsg F).symm p.1.1 r, (p.1.2.1 r, p.1.2.2 r))
        left_inv := fun ω ↦ by
          funext r
          dsimp only
          have h1 : (packMsg F).symm (packMsg F (fun r' ↦ (e₁ (ω r')).1)) r = (e₁ (ω r)).1 :=
            congrFun ((packMsg F).symm_apply_apply fun r' ↦ (e₁ (ω r')).1) r
          rw [h1]
          exact e₁.symm_apply_apply (ω r)
        right_inv := fun ⟨⟨w, z, z'⟩, ()⟩ ↦ by
          have hstep : ∀ r, e₁ (e₁.symm ((packMsg F).symm w r, (z r, z' r))) =
              ((packMsg F).symm w r, (z r, z' r)) := fun r ↦ e₁.apply_symm_apply _
          simp only [hstep, (packMsg F).apply_symm_apply] }
    rw [csaMultiRoundMeasure_def]
    refine qaryMutualInfo_eq_zero_of_prod_equiv F e fun ω ↦ ?_
    dsimp [e, W, V]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · exact congrArg (packMsg F) (funext fun r ↦ congrArg (fun q ↦ q.1) (he₁ (ω r)))
    · funext r; exact congrArg (fun q ↦ q.2.1) (he₁ (ω r))
    · funext r; exact congrArg (fun q ↦ q.2.2) (he₁ (ω r))
  have hW_V : qaryCondEntropy F W (fun ω ↦ (WF ω, V ω)) (csaMultiRoundMeasure F K L₀ E t) =
      qaryCondEntropy F W WF (csaMultiRoundMeasure F K L₀ E t) :=
    qaryCondEntropy_cond_eq_of_indep_det F hindep
      (qaryCondEntropy_comp_self F id W (csaMultiRoundMeasure F K L₀ E t))
      (qaryCondEntropy_comp_self F (linearCombMsg f) W (csaMultiRoundMeasure F K L₀ E t))
      (qaryCondEntropy_comp_self F id V (csaMultiRoundMeasure F K L₀ E t))
  have hswap : qaryCondEntropy F W (fun ω ↦ (V ω, WF ω)) (csaMultiRoundMeasure F K L₀ E t) =
      qaryCondEntropy F W (fun ω ↦ (WF ω, V ω)) (csaMultiRoundMeasure F K L₀ E t) :=
    qaryCondEntropy_comp_equiv_right F MeasurableEquiv.prodComm W
      (fun ω ↦ (WF ω, V ω)) (csaMultiRoundMeasure F K L₀ E t)
  have hMI_V : qaryCondMutualInfo F V W WF (csaMultiRoundMeasure F K L₀ E t) = 0 := by
    rw [qaryCondMutualInfo_comm, qaryCondMutualInfo_eq_cond_sub, hswap, hW_V, sub_self]
  let gObs : (((Fin t → Fin K → Fin L₀ → Fin E → F) × (Fin t → Fin L₀ → Fin K → F)) ×
      (Fin (t * L₀) → F)) →
      (Fin N → Fin t → F) × (Fin N → Fin t → Fin L₀ → Fin K → F) ×
        (Fin t → Fin L₀ → Fin K → F) := fun p ↦
    (fun n r ↦ (gObs₁ ((p.1.1 r, p.1.2 r), (packVec F).symm p.2 r)).1 n,
      fun n r ↦ (gObs₁ ((p.1.1 r, p.1.2 r), (packVec F).symm p.2 r)).2.1 n,
      fun r ↦ (gObs₁ ((p.1.1 r, p.1.2 r), (packVec F).symm p.2 r)).2.2)
  have hObs_eq : Obs = gObs ∘ (fun ω ↦ (V ω, WF ω)) := by
    funext ω
    dsimp [Obs, gObs, V, WF, W]
    have hpack : ∀ r, (packVec F).symm
        (linearCombMsgRV f (fun ω' ↦ packMsg F (fun r' ↦ (ω' r').1)) ω) r =
        linearCombMsg f (ω r).1 := fun r ↦ by
      rw [linearCombMsgRV_apply, linearCombMsg_packMsg]
      exact congrFun ((packVec F).symm_apply_apply _) r
    simp_rw [hpack, ← hObs₁]
  have hObs_det : qaryCondEntropy F Obs (fun ω ↦ (V ω, WF ω))
      (csaMultiRoundMeasure F K L₀ E t) = 0 := by
    rw [hObs_eq]
    exact qaryCondEntropy_comp_self F gObs (fun ω ↦ (V ω, WF ω))
      (csaMultiRoundMeasure F K L₀ E t)
  rw [qaryCondMutualInfo_comm]
  linarith [qaryCondMutualInfo_le_of_det_left F (V := W) hObs_det,
    qaryCondMutualInfo_nonneg F Obs W WF (csaMultiRoundMeasure F K L₀ E t)]

private theorem csaMultiRound_collector_privacy_server {K N L₀ E t : ℕ}
    {α : Fin N → F} {ι : Fin L₀ → F} (hαι : ∀ n l, α n + ι l ≠ 0)
    (n : Fin N) (f f' : Fin K → F) :
    (csaMultiRoundMeasure F K L₀ E t).map
      (fun ω ↦ (fun r ↦ csaAnswer α ι (ω r).1 (ω r).2.1 f (ω r).2.2 n,
        fun r ↦ csaQuery α ι f (ω r).2.2 n, packMsg F (fun r ↦ (ω r).1))) =
    (csaMultiRoundMeasure F K L₀ E t).map
      (fun ω ↦ (fun r ↦ csaAnswer α ι (ω r).1 (ω r).2.1 f' (ω r).2.2 n,
        fun r ↦ csaQuery α ι f' (ω r).2.2 n, packMsg F (fun r ↦ (ω r).1))) := by
  let σ : csaMultiRoundSampleSpace F K L₀ E t ≃ csaMultiRoundSampleSpace F K L₀ E t :=
    { toFun := fun ω r ↦
        ((ω r).1, (ω r).2.1, fun l k ↦ (ω r).2.2 l k + (ι l + α n)⁻¹ * (f' k - f k))
      invFun := fun ω r ↦
        ((ω r).1, (ω r).2.1, fun l k ↦ (ω r).2.2 l k + (ι l + α n)⁻¹ * (f k - f' k))
      left_inv := fun ω ↦ by
        funext r
        exact Prod.ext rfl (Prod.ext rfl (by funext l k; ring))
      right_inv := fun ω ↦ by
        funext r
        exact Prod.ext rfl (Prod.ext rfl (by funext l k; ring)) }
  have hQ : ∀ (ω : csaMultiRoundSampleSpace F K L₀ E t) (r : Fin t),
      csaQuery α ι f (σ ω r).2.2 n = csaQuery α ι f' (ω r).2.2 n := fun ω r ↦ by
    funext l k
    rw [csaQuery_apply, csaQuery_apply]
    dsimp [σ]
    have ha : ι l + α n ≠ 0 := by rw [add_comm]; exact hαι n l
    field_simp
    ring
  have hA : ∀ (ω : csaMultiRoundSampleSpace F K L₀ E t) (r : Fin t),
      csaAnswer α ι (σ ω r).1 (σ ω r).2.1 f (σ ω r).2.2 n =
        csaAnswer α ι (ω r).1 (ω r).2.1 f' (ω r).2.2 n := fun ω r ↦ by
    rw [csaAnswer_def, csaAnswer_def, hQ ω r]
    rfl
  let g := fun (ω : csaMultiRoundSampleSpace F K L₀ E t) ↦
    (fun r ↦ csaAnswer α ι (ω r).1 (ω r).2.1 f (ω r).2.2 n,
      fun r ↦ csaQuery α ι f (ω r).2.2 n, packMsg F (fun r ↦ (ω r).1))
  have hcomp : (fun (ω : csaMultiRoundSampleSpace F K L₀ E t) ↦
      (fun r ↦ csaAnswer α ι (ω r).1 (ω r).2.1 f' (ω r).2.2 n,
        fun r ↦ csaQuery α ι f' (ω r).2.2 n, packMsg F (fun r ↦ (ω r).1))) = g ∘ σ := by
    funext ω
    dsimp [g]
    refine Prod.ext (funext fun r ↦ (hA ω r).symm) (Prod.ext (funext fun r ↦ (hQ ω r).symm) rfl)
  rw [hcomp, csaMultiRoundMeasure_def]
  exact (map_uniformFintype_comp_equiv σ g).symm

private theorem csaMultiRound_upload_det {K N L₀ E t : ℕ}
    (α : Fin N → F) (ι : Fin L₀ → F) (k : Fin K) :
    qaryCondEntropy F
      (fun (ω : csaMultiRoundSampleSpace F K L₀ E t) (n : Fin N) (r : Fin t) ↦
        csaUpload α ι ((ω r).1 k) ((ω r).2.1 k) n)
      (fun ω ↦ (packMsg F (fun r ↦ (ω r).1) k, fun r ↦ (ω r).2.1 k))
      (csaMultiRoundMeasure F K L₀ E t) = 0 := by
  let g : (Fin (t * L₀) → F) × (Fin t → Fin L₀ → Fin E → F) →
      (Fin N → Fin t → Fin L₀ → F) :=
    fun p n r ↦ csaUpload α ι (fun l ↦ p.1 (finProdFinEquiv (r, l))) (p.2 r) n
  have hcomp : (fun (ω : csaMultiRoundSampleSpace F K L₀ E t) n r ↦
      csaUpload α ι ((ω r).1 k) ((ω r).2.1 k) n) =
      g ∘ (fun ω ↦ (packMsg F (fun r ↦ (ω r).1) k, fun r ↦ (ω r).2.1 k)) := by
    funext ω n r
    change csaUpload α ι ((ω r).1 k) ((ω r).2.1 k) n =
      csaUpload α ι
        (fun l ↦ (packMsg F (fun r' ↦ (ω r').1)) k (finProdFinEquiv (r, l))) ((ω r).2.1 k) n
    have hmsg : (fun l ↦ (packMsg F (fun r' ↦ (ω r').1)) k (finProdFinEquiv (r, l))) =
        (ω r).1 k := by
      funext l
      exact congrArg (fun p : Fin t × Fin L₀ ↦ (ω p.1).1 k p.2)
        (finProdFinEquiv.symm_apply_apply (r, l))
    rw [hmsg]
  rw [hcomp, qaryCondEntropy_comp_self]

private theorem csaMultiRound_query_det {K N L₀ E t : ℕ}
    (α : Fin N → F) (ι : Fin L₀ → F) (f : Fin K → F) (n : Fin N) :
    qaryCondEntropy F
      (fun (ω : csaMultiRoundSampleSpace F K L₀ E t) (r : Fin t) ↦
        csaQuery α ι f (ω r).2.2 n)
      (fun ω r ↦ (ω r).2.2) (csaMultiRoundMeasure F K L₀ E t) = 0 := by
  let g : (Fin t → Fin L₀ → Fin K → F) → (Fin t → Fin L₀ → Fin K → F) :=
    fun z' r ↦ csaQuery α ι f (z' r) n
  have hcomp : (fun (ω : csaMultiRoundSampleSpace F K L₀ E t) (r : Fin t) ↦
      csaQuery α ι f (ω r).2.2 n) = g ∘ (fun ω r ↦ (ω r).2.2) := rfl
  rw [hcomp, qaryCondEntropy_comp_self]

private theorem qaryCondMutualInfo_eq_zero_of_indep_det_mr (F' : Type*) [Fintype F']
    {Ω X Y W₀ Z₀ : Type*} [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Finite Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [Fintype W₀] [MeasurableSpace W₀] [MeasurableSingletonClass W₀]
    [Fintype Z₀] [MeasurableSpace Z₀] [MeasurableSingletonClass Z₀]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : Ω → X} {V : Ω → Y} {Obs : Ω → Z₀}
    (proj : X → W₀) (gObs : Y × W₀ → Z₀) (hindep : qaryMutualInfo F' W V P = 0)
    (hObs : ∀ ω, Obs ω = gObs (V ω, proj (W ω))) :
    qaryCondMutualInfo F' W Obs (fun ω ↦ proj (W ω)) P = 0 := by
  cases nonempty_fintype Y
  let WF : Ω → W₀ := fun ω ↦ proj (W ω)
  have hW_V : qaryCondEntropy F' W (fun ω ↦ (WF ω, V ω)) P = qaryCondEntropy F' W WF P :=
    qaryCondEntropy_cond_eq_of_indep_det F' hindep
      (qaryCondEntropy_comp_self F' id W P)
      (qaryCondEntropy_comp_self F' proj W P)
      (qaryCondEntropy_comp_self F' id V P)
  have hswap : qaryCondEntropy F' W (fun ω ↦ (V ω, WF ω)) P =
      qaryCondEntropy F' W (fun ω ↦ (WF ω, V ω)) P :=
    qaryCondEntropy_comp_equiv_right F' MeasurableEquiv.prodComm W (fun ω ↦ (WF ω, V ω)) P
  have hMI_V : qaryCondMutualInfo F' V W WF P = 0 := by
    rw [qaryCondMutualInfo_comm, qaryCondMutualInfo_eq_cond_sub, hswap, hW_V, sub_self]
  have hObs_eq : Obs = gObs ∘ (fun ω ↦ (V ω, WF ω)) := funext hObs
  have hObs_det : qaryCondEntropy F' Obs (fun ω ↦ (V ω, WF ω)) P = 0 := by
    rw [hObs_eq]
    exact qaryCondEntropy_comp_self F' gObs (fun ω ↦ (V ω, WF ω)) P
  rw [qaryCondMutualInfo_comm]
  linarith [qaryCondMutualInfo_le_of_det_left F' (V := W) hObs_det,
    qaryCondMutualInfo_nonneg F' Obs W WF P]

/-- **Multi-round CSA `EpidemiologicalScheme`** of message length $L = t \cdot L_0$ across $t$
independent parallel rounds for $N = L_0 + (E + 1)$ servers (Section III line 246, Section V). -/
def csaMultiRoundScheme {K L₀ E : ℕ} (hE : 1 ≤ E)
    (α : Fin (L₀ + (E + 1)) → F) (ι : Fin L₀ → F)
    (hαι : ∀ n l, α n + ι l ≠ 0) (hα : Function.Injective α) (t : ℕ) :
    EpidemiologicalScheme F (csaMultiRoundSampleSpace F K L₀ E t)
      (csaMultiRoundMeasure F K L₀ E t) K (L₀ + (E + 1)) E (t * L₀)
      (Fin t → Fin L₀ → Fin E → F) (Fin t → Fin L₀ → F)
      (Fin t → Fin L₀ → Fin K → F) (Fin t → Fin L₀ → Fin K → F) (Fin t → F) where
  W := fun ω ↦ packMsg F (fun r ↦ (ω r).1)
  Z := fun ω k r ↦ (ω r).2.1 k
  D := fun k n ω r ↦ csaUpload α ι ((ω r).1 k) ((ω r).2.1 k) n
  Z' := fun ω r ↦ (ω r).2.2
  Q := fun f n ω r ↦ @ite _ (f = 0) (Classical.propDecidable _) 0 (csaQuery α ι f (ω r).2.2 n)
  answerFn := fun _ q d r ↦ ∑ l : Fin L₀, ∑ k : Fin K, d k r l * q r l k
  A := fun f n ω r ↦
    @ite _ (f = 0) (Classical.propDecidable _) 0 (csaAnswer α ι (ω r).1 (ω r).2.1 f (ω r).2.2 n)
  answer_eq := fun f n ω ↦ by
    classical
    by_cases hf : f = 0
    · funext r
      dsimp only
      rw [ite_eq_left_of_eq_true _ _ (eq_true hf), ite_eq_left_of_eq_true _ _ (eq_true hf)]
      simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero]
    · funext r
      dsimp only
      rw [ite_eq_right_of_eq_false _ _ (eq_false hf), ite_eq_right_of_eq_false _ _ (eq_false hf)]
      rw [csaAnswer_def]; simp_rw [csaServerStorage_apply]
  reconstruct := fun ans _ _ _ ↦ packVec F (fun r ↦ csaReconstruct α ι (fun n ↦ ans n r))
  msg_uniform := csaMultiRound_msg_uniform F
  user_privacy_servers := fun S hS ↦
    csaMultiRound_user_privacy_servers F (by omega) hαι hα S hS
  upload_det := csaMultiRound_upload_det F α ι
  query_det := fun f n ↦ by
    classical
    by_cases hf : f = 0
    · have hcomp : (fun (_ : csaMultiRoundSampleSpace F K L₀ E t) (_ : Fin t) ↦
          (0 : Fin L₀ → Fin K → F)) =
          (fun _ : Fin t → Fin L₀ → Fin K → F ↦ (0 : Fin t → Fin L₀ → Fin K → F)) ∘
            (fun ω r ↦ (ω r).2.2) := rfl
      have hQ : (fun (ω : csaMultiRoundSampleSpace F K L₀ E t) (r : Fin t) ↦
          @ite _ (f = 0) (Classical.propDecidable _) (0 : Fin L₀ → Fin K → F)
            (csaQuery α ι f (ω r).2.2 n)) =
          (fun (_ : csaMultiRoundSampleSpace F K L₀ E t) (_ : Fin t) ↦ 0) := by
        funext ω r; exact ite_eq_left_of_eq_true _ _ (eq_true hf)
      rw [hQ, hcomp, qaryCondEntropy_comp_self]
    · have hQ : (fun (ω : csaMultiRoundSampleSpace F K L₀ E t) (r : Fin t) ↦
          @ite _ (f = 0) (Classical.propDecidable _) (0 : Fin L₀ → Fin K → F)
            (csaQuery α ι f (ω r).2.2 n)) =
          (fun ω r ↦ csaQuery α ι f (ω r).2.2 n) := by
        funext ω r; exact ite_eq_right_of_eq_false _ _ (eq_false hf)
      rw [hQ]
      exact csaMultiRound_query_det F α ι f n
  msg_noise_query_indep := fun f ↦ by
    classical
    by_cases hf : f = 0
    · have hQ : (fun (ω : csaMultiRoundSampleSpace F K L₀ E t) ↦
          (fun n r ↦ @ite _ (f = 0) (Classical.propDecidable _) (0 : Fin L₀ → Fin K → F)
              (csaQuery α ι f (ω r).2.2 n),
           fun r ↦ (ω r).2.2)) =
          (fun (ω : csaMultiRoundSampleSpace F K L₀ E t) ↦
            (fun _ _ ↦ (0 : Fin L₀ → Fin K → F), fun r ↦ (ω r).2.2)) := by
        funext ω; refine Prod.ext (funext fun n ↦ funext fun r ↦ ?_) rfl
        exact ite_eq_left_of_eq_true _ _ (eq_true hf)
      rw [hQ]
      let U := fun (ω : csaMultiRoundSampleSpace F K L₀ E t) ↦
        (packMsg F (fun r ↦ (ω r).1), fun k r ↦ (ω r).2.1 k)
      let Z' := fun (ω : csaMultiRoundSampleSpace F K L₀ E t) r ↦ (ω r).2.2
      let e : csaMultiRoundSampleSpace F K L₀ E t ≃
          (((Fin K → Fin (t * L₀) → F) × (Fin K → Fin t → Fin L₀ → Fin E → F)) ×
            (Fin t → Fin L₀ → Fin K → F)) × PUnit.{1} :=
        { toFun := fun ω ↦ ((U ω, Z' ω), PUnit.unit)
          invFun := fun p r ↦ ((packMsg F).symm p.1.1.1 r, fun k ↦ p.1.1.2 k r, p.1.2 r)
          left_inv := fun ω ↦ by
            funext r
            have h1 : (packMsg F).symm (packMsg F (fun r' ↦ (ω r').1)) r = (ω r).1 :=
              congrFun ((packMsg F).symm_apply_apply fun r' ↦ (ω r').1) r
            exact Prod.ext h1 rfl
          right_inv := fun ⟨⟨⟨W, z⟩, z'⟩, _⟩ ↦ by
            refine Prod.ext (Prod.ext (Prod.ext ?_ rfl) rfl) rfl
            exact (packMsg F).apply_symm_apply W }
      have hUZ' : qaryMutualInfo F U Z' (csaMultiRoundMeasure F K L₀ E t) = 0 := by
        rw [csaMultiRoundMeasure_def]
        exact qaryMutualInfo_eq_zero_of_prod_equiv F e fun _ ↦ rfl
      let gQ : (Fin t → Fin L₀ → Fin K → F) →
          (Fin (L₀ + (E + 1)) → Fin t → Fin L₀ → Fin K → F) := fun _ _ _ ↦ 0
      have hQ_det : qaryCondEntropy F (fun ω ↦ gQ (Z' ω)) Z'
          (csaMultiRoundMeasure F K L₀ E t) = 0 :=
        qaryCondEntropy_comp_self F gQ Z' (csaMultiRoundMeasure F K L₀ E t)
      linarith [qaryCondEntropy_add_det_right F (U := U) hQ_det,
        qaryMutualInfo_eq_sub_qaryCondEntropy F U (fun ω ↦ (gQ (Z' ω), Z' ω))
          (csaMultiRoundMeasure F K L₀ E t),
        qaryMutualInfo_eq_sub_qaryCondEntropy F U Z' (csaMultiRoundMeasure F K L₀ E t)]
    · have hQ : (fun (ω : csaMultiRoundSampleSpace F K L₀ E t) ↦
          (fun n r ↦ @ite _ (f = 0) (Classical.propDecidable _) (0 : Fin L₀ → Fin K → F)
              (csaQuery α ι f (ω r).2.2 n),
           fun r ↦ (ω r).2.2)) =
          (fun ω ↦ (fun n r ↦ csaQuery α ι f (ω r).2.2 n, fun r ↦ (ω r).2.2)) := by
        funext ω; refine Prod.ext (funext fun n ↦ funext fun r ↦ ?_) rfl
        exact ite_eq_right_of_eq_false _ _ (eq_false hf)
      rw [hQ]
      exact csaMultiRound_msg_noise_query_indep F α ι f
  user_privacy_collector := fun f ↦ by
    classical
    by_cases hf : f = 0
    · have hObs : (fun (ω : csaMultiRoundSampleSpace F K L₀ E t) ↦
          (fun n r ↦ @ite _ (f = 0) (Classical.propDecidable _) (0 : F)
              (csaAnswer α ι (ω r).1 (ω r).2.1 f (ω r).2.2 n),
           fun n r ↦ @ite _ (f = 0) (Classical.propDecidable _) (0 : Fin L₀ → Fin K → F)
              (csaQuery α ι f (ω r).2.2 n),
           fun r ↦ (ω r).2.2)) =
          (fun ω ↦ (fun _ _ ↦ 0, fun _ _ ↦ 0, fun r ↦ (ω r).2.2)) := by
        funext ω
        refine Prod.ext (funext fun _ ↦ funext fun _ ↦ ite_eq_left_of_eq_true _ _ (eq_true hf))
          (Prod.ext (funext fun _ ↦ funext fun _ ↦
            ite_eq_left_of_eq_true _ _ (eq_true hf)) rfl)
      rw [hObs]
      have hindep : qaryMutualInfo F
          (fun (ω : csaMultiRoundSampleSpace F K L₀ E t) ↦ packMsg F (fun r ↦ (ω r).1))
          (fun ω r ↦ (ω r).2.2) (csaMultiRoundMeasure F K L₀ E t) = 0 := by
        let e : csaMultiRoundSampleSpace F K L₀ E t ≃
            ((Fin K → Fin (t * L₀) → F) × (Fin t → Fin L₀ → Fin K → F)) ×
              (Fin t → Fin K → Fin L₀ → Fin E → F) :=
          { toFun := fun ω ↦ ((packMsg F (fun r ↦ (ω r).1), fun r ↦ (ω r).2.2),
              fun r ↦ (ω r).2.1)
            invFun := fun p r ↦ ((packMsg F).symm p.1.1 r, p.2 r, p.1.2 r)
            left_inv := fun ω ↦ by
              funext r
              have h1 : (packMsg F).symm (packMsg F (fun r' ↦ (ω r').1)) r = (ω r).1 :=
                congrFun ((packMsg F).symm_apply_apply fun r' ↦ (ω r').1) r
              exact Prod.ext h1 rfl
            right_inv := fun ⟨⟨W, z'⟩, z⟩ ↦ by
              refine Prod.ext (Prod.ext ?_ rfl) rfl
              exact (packMsg F).apply_symm_apply W }
        rw [csaMultiRoundMeasure_def]
        exact qaryMutualInfo_eq_zero_of_prod_equiv F e fun _ ↦ rfl
      refine qaryCondMutualInfo_eq_zero_of_indep_det_mr F (linearCombMsg f)
        (fun p ↦ (fun _ _ ↦ 0, fun _ _ ↦ 0, p.1)) hindep fun _ ↦ rfl
    · have hObs : (fun (ω : csaMultiRoundSampleSpace F K L₀ E t) ↦
          (fun n r ↦ @ite _ (f = 0) (Classical.propDecidable _) (0 : F)
              (csaAnswer α ι (ω r).1 (ω r).2.1 f (ω r).2.2 n),
           fun n r ↦ @ite _ (f = 0) (Classical.propDecidable _) (0 : Fin L₀ → Fin K → F)
              (csaQuery α ι f (ω r).2.2 n),
           fun r ↦ (ω r).2.2)) =
          (fun ω ↦ (fun n r ↦ csaAnswer α ι (ω r).1 (ω r).2.1 f (ω r).2.2 n,
           fun n r ↦ csaQuery α ι f (ω r).2.2 n, fun r ↦ (ω r).2.2)) := by
        funext ω
        refine Prod.ext (funext fun _ ↦ funext fun _ ↦ ite_eq_right_of_eq_false _ _ (eq_false hf))
          (Prod.ext (funext fun _ ↦ funext fun _ ↦
            ite_eq_right_of_eq_false _ _ (eq_false hf)) rfl)
      rw [hObs]
      exact csaMultiRound_user_privacy_collector F hE α ι hαι f hf
  collector_privacy_server := fun n f f' hff' ↦ by
    have hf : f ≠ 0 := hff'.ne_zero 0
    have hf' : f' ≠ 0 := hff'.ne_zero 1
    have hL : (fun (ω : csaMultiRoundSampleSpace F K L₀ E t) ↦
        (fun r ↦ @ite _ (f = 0) (Classical.propDecidable _) (0 : F)
            (csaAnswer α ι (ω r).1 (ω r).2.1 f (ω r).2.2 n),
         fun r ↦ @ite _ (f = 0) (Classical.propDecidable _) (0 : Fin L₀ → Fin K → F)
            (csaQuery α ι f (ω r).2.2 n),
         packMsg F (fun r ↦ (ω r).1))) =
        (fun ω ↦ (fun r ↦ csaAnswer α ι (ω r).1 (ω r).2.1 f (ω r).2.2 n,
         fun r ↦ csaQuery α ι f (ω r).2.2 n, packMsg F (fun r ↦ (ω r).1))) := by
      funext ω
      refine Prod.ext (funext fun _ ↦ ite_eq_right_of_eq_false _ _ (eq_false hf))
        (Prod.ext (funext fun _ ↦ ite_eq_right_of_eq_false _ _ (eq_false hf)) rfl)
    have hR : (fun (ω : csaMultiRoundSampleSpace F K L₀ E t) ↦
        (fun r ↦ @ite _ (f' = 0) (Classical.propDecidable _) (0 : F)
            (csaAnswer α ι (ω r).1 (ω r).2.1 f' (ω r).2.2 n),
         fun r ↦ @ite _ (f' = 0) (Classical.propDecidable _) (0 : Fin L₀ → Fin K → F)
            (csaQuery α ι f' (ω r).2.2 n),
         packMsg F (fun r ↦ (ω r).1))) =
        (fun ω ↦ (fun r ↦ csaAnswer α ι (ω r).1 (ω r).2.1 f' (ω r).2.2 n,
         fun r ↦ csaQuery α ι f' (ω r).2.2 n, packMsg F (fun r ↦ (ω r).1))) := by
      funext ω
      refine Prod.ext (funext fun _ ↦ ite_eq_right_of_eq_false _ _ (eq_false hf'))
        (Prod.ext (funext fun _ ↦ ite_eq_right_of_eq_false _ _ (eq_false hf')) rfl)
    rw [hL, hR]
    exact csaMultiRound_collector_privacy_server F hαι n f f'

variable {F}

/-- The multi-round CSA scheme reconstructs $W^{\mathbf{f}}$ exactly on every sample point. -/
theorem csaMultiRoundScheme_reconstructedMsg_eq {K L₀ E : ℕ} (hE : 1 ≤ E)
    {α : Fin (L₀ + (E + 1)) → F} {ι : Fin L₀ → F} (hαι : ∀ n l, α n + ι l ≠ 0)
    (hα : Function.Injective α) (hι : Function.Injective ι) (t : ℕ) (f : Fin K → F) :
    (csaMultiRoundScheme F hE α ι hαι hα t).reconstructedMsg f =
      linearCombMsgRV f (csaMultiRoundScheme F hE α ι hαι hα t).W := by
  funext ω
  classical
  by_cases hf : f = 0
  · subst hf
    rw [EpidemiologicalScheme.reconstructedMsg_def, linearCombMsgRV_apply]
    change packVec F (fun r ↦ csaReconstruct α ι (fun n ↦
        @ite _ ((0 : Fin K → F) = 0) (Classical.propDecidable _) (0 : F)
          (csaAnswer α ι (ω r).1 (ω r).2.1 0 (ω r).2.2 n))) =
      linearCombMsg 0 (packMsg F fun r ↦ (ω r).1)
    ext idx
    dsimp [packVec]
    rw [csaReconstruct_apply, linearCombMsg_apply]
    have hzero : (fun n : Fin (L₀ + (E + 1)) ↦
        @ite _ ((0 : Fin K → F) = 0) (Classical.propDecidable _) (0 : F)
          (csaAnswer α ι (ω (finProdFinEquiv.symm idx).1).1
            (ω (finProdFinEquiv.symm idx).1).2.1 0
            (ω (finProdFinEquiv.symm idx).1).2.2 n) / csaDelta α ι n) = 0 := by
      funext n
      rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), zero_div, Pi.zero_apply]
    rw [hzero, Matrix.mulVec_zero, Pi.zero_apply]
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero]
  · rw [EpidemiologicalScheme.reconstructedMsg_def, linearCombMsgRV_apply]
    change packVec F (fun r ↦ csaReconstruct α ι (fun n ↦
        @ite _ (f = 0) (Classical.propDecidable _) (0 : F)
          (csaAnswer α ι (ω r).1 (ω r).2.1 f (ω r).2.2 n))) =
      linearCombMsg f (packMsg F fun r ↦ (ω r).1)
    have hA : ∀ r, (fun n ↦ @ite _ (f = 0) (Classical.propDecidable _) (0 : F)
        (csaAnswer α ι (ω r).1 (ω r).2.1 f (ω r).2.2 n)) =
        fun n ↦ csaAnswer α ι (ω r).1 (ω r).2.1 f (ω r).2.2 n := fun r ↦ by
      funext n; exact ite_eq_right_of_eq_false _ _ (eq_false hf)
    simp_rw [hA]
    rw [linearCombMsg_packMsg]
    congr 1
    funext r
    exact csaReconstruct_csaAnswer hαι hα hι (ω r).1 (ω r).2.1 f (ω r).2.2

/-- The multi-round CSA scheme achieves zero decoding error probability for every $\mathbf{f}$. -/
theorem csaMultiRoundScheme_decodingErrorProb_eq_zero {K L₀ E : ℕ} (hE : 1 ≤ E)
    {α : Fin (L₀ + (E + 1)) → F} {ι : Fin L₀ → F} (hαι : ∀ n l, α n + ι l ≠ 0)
    (hα : Function.Injective α) (hι : Function.Injective ι) (t : ℕ) (f : Fin K → F) :
    (csaMultiRoundScheme F hE α ι hαι hα t).decodingErrorProb f = 0 := by
  change (csaMultiRoundMeasure F K L₀ E t).real
    {ω | (csaMultiRoundScheme F hE α ι hαι hα t).reconstructedMsg f ω ≠
      linearCombMsgRV f (csaMultiRoundScheme F hE α ι hαι hα t).W ω} = 0
  rw [csaMultiRoundScheme_reconstructedMsg_eq hE hαι hα hι t f]
  simp

/-- The multi-round CSA scheme achieves zero worst-case decoding error probability ($P_e = 0$). -/
theorem csaMultiRoundScheme_maxDecodingErrorProb_eq_zero {K L₀ E : ℕ} (hE : 1 ≤ E)
    {α : Fin (L₀ + (E + 1)) → F} {ι : Fin L₀ → F} (hαι : ∀ n l, α n + ι l ≠ 0)
    (hα : Function.Injective α) (hι : Function.Injective ι) (t : ℕ) :
    (csaMultiRoundScheme F (K := K) hE α ι hαι hα t).maxDecodingErrorProb = 0 :=
  (EpidemiologicalScheme.maxDecodingErrorProb_eq_zero_iff _).mpr
    (csaMultiRoundScheme_decodingErrorProb_eq_zero hE hαι hα hι t)

/-- Each server answer $A_n^{\mathbf{f}} \in F^t$ in the $t$-round CSA scheme satisfies
$H_q(A_n^{\mathbf{f}}) \le t$. -/
theorem qaryEntropy_csaMultiRoundScheme_answer_le {K L₀ E : ℕ} (hE : 1 ≤ E)
    {α : Fin (L₀ + (E + 1)) → F} {ι : Fin L₀ → F} (hαι : ∀ n l, α n + ι l ≠ 0)
    (hα : Function.Injective α) (t : ℕ) (f : Fin K → F) (n : Fin (L₀ + (E + 1))) :
    qaryEntropy F ((csaMultiRoundScheme F hE α ι hαι hα t).A f n)
        (csaMultiRoundMeasure F K L₀ E t) ≤ (t : ℝ) := by
  change shannonEntropyRVReal ((csaMultiRoundScheme F hE α ι hαι hα t).A f n)
      (csaMultiRoundMeasure F K L₀ E t) / Real.log (Fintype.card F) ≤ (t : ℝ)
  rw [div_le_iff₀ (log_card_pos F)]
  have hle := shannonEntropyReal_le_log_card
    ((csaMultiRoundMeasure F K L₀ E t).map ((csaMultiRoundScheme F hE α ι hαι hα t).A f n))
  have hlog : Real.log (Fintype.card (Fin t → F)) = (t : ℝ) * Real.log (Fintype.card F) := by
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow]
  rwa [← hlog]

/-- **Multi-round CSA communication rate lower bound** (Section III line 246, Section V Eq. (57)):
for $L_0 \ge 1$, $t \ge 1$, and $\mathbf{f} \ne 0$,
$\frac{L_0}{L_0 + E + 1} \le R(\mathbf{f}) \le 1$. -/
theorem le_csaMultiRoundScheme_commRate {K L₀ E : ℕ} (hL₀ : 1 ≤ L₀) (hE : 1 ≤ E)
    {α : Fin (L₀ + (E + 1)) → F} {ι : Fin L₀ → F} (hαι : ∀ n l, α n + ι l ≠ 0)
    (hα : Function.Injective α) (hι : Function.Injective ι) {t : ℕ} (ht : 1 ≤ t)
    {f : Fin K → F} (hf : f ≠ 0) :
    (L₀ : ℝ) / ((L₀ + (E + 1) : ℕ) : ℝ) ≤
        (csaMultiRoundScheme F hE α ι hαι hα t).commRate f ∧
      (csaMultiRoundScheme F hE α ι hαι hα t).commRate f ≤ 1 := by
  let S := csaMultiRoundScheme F (K := K) hE α ι hαι hα t
  let P := csaMultiRoundMeasure F K L₀ E t
  let C : csaMultiRoundSampleSpace F K L₀ E t → PUnit.{1} := fun _ ↦ PUnit.unit
  have hCond_eq : ∀ {X : Type _} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
      (U : csaMultiRoundSampleSpace F K L₀ E t → X), qaryCondEntropy F U C P = qaryEntropy F U P :=
    fun U ↦ by
      change condEntropyRVReal U C P / Real.log (Fintype.card F) =
        shannonEntropyRVReal U P / Real.log (Fintype.card F)
      rw [condEntropyRVReal_const_right PUnit.unit Measurable.of_discrete.aemeasurable]
  let recFn : (Fin (L₀ + (E + 1)) → Fin t → F) → (Fin (t * L₀) → F) :=
    fun ans ↦ packVec F (fun r ↦ csaReconstruct α ι (fun n ↦ ans n r))
  have hcomp : linearCombMsgRV f S.W = recFn ∘ (fun ω n ↦ S.A f n ω) := by
    funext ω
    exact (congrFun (csaMultiRoundScheme_reconstructedMsg_eq hE hαι hα hι t f) ω).symm
  have hle1 : qaryEntropy F (linearCombMsgRV f S.W) P ≤ qaryEntropy F (fun ω n ↦ S.A f n ω) P := by
    rw [← hCond_eq (linearCombMsgRV f S.W), ← hCond_eq (fun ω n ↦ S.A f n ω), hcomp]
    exact qaryCondEntropy_comp_left_le F recFn (fun ω n ↦ S.A f n ω) C P
  have hle2 : qaryEntropy F (fun ω n ↦ S.A f n ω) P ≤
      ∑ n : Fin (L₀ + (E + 1)), qaryEntropy F (S.A f n) P := by
    rw [← hCond_eq (fun ω n ↦ S.A f n ω), ← qaryCondEntropy_subTuple_univ]
    refine (qaryCondEntropy_subTuple_le_sum F (S.A f) C P Finset.univ).trans_eq ?_
    exact Finset.sum_congr rfl fun n _ ↦ hCond_eq (S.A f n)
  have hlow : ((t * L₀ : ℕ) : ℝ) ≤ ∑ n : Fin (L₀ + (E + 1)), qaryEntropy F (S.A f n) P := by
    linarith [qaryEntropy_linearCombMsgRV hf S.msg_uniform]
  have hhigh : (∑ n : Fin (L₀ + (E + 1)), qaryEntropy F (S.A f n) P) ≤
      ((L₀ + (E + 1) : ℕ) : ℝ) * (t : ℝ) := by
    refine (Finset.sum_le_sum fun n _ ↦
      qaryEntropy_csaMultiRoundScheme_answer_le hE hαι hα t f n).trans_eq ?_
    simp
  have hL_pos : (0 : ℝ) < ((t * L₀ : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (by omega) (by omega)
  have ht_ne : (t : ℝ) ≠ 0 := by exact_mod_cast (by omega : t ≠ 0)
  have hsum_pos : 0 < ∑ n : Fin (L₀ + (E + 1)), qaryEntropy F (S.A f n) P :=
    lt_of_lt_of_le hL_pos hlow
  refine ⟨?_, (div_le_one hsum_pos).mpr hlow⟩
  have heq : (L₀ : ℝ) / ((L₀ + (E + 1) : ℕ) : ℝ) =
      ((t * L₀ : ℕ) : ℝ) / (((L₀ + (E + 1) : ℕ) : ℝ) * (t : ℝ)) := by
    push_cast
    rw [mul_comm (t : ℝ) (L₀ : ℝ), mul_div_mul_right _ _ ht_ne]
  rw [heq]
  exact div_le_div_of_nonneg_left hL_pos.le hsum_pos hhigh

end MultiRoundCSA

section MultiRoundCSAZero

variable (F : Type*) [Field F] [Fintype F] [MeasurableSpace F] [MeasurableSingletonClass F]

/-- Canonical sample space for $t$ independent parallel rounds of the $E = 0$ CSA scheme. -/
abbrev csaZeroMultiRoundSampleSpace (K L₀ t : ℕ) : Type _ :=
  Fin t → csaZeroSampleSpace F K L₀

omit [Field F] [Fintype F] in
local instance instDiscreteMeasurableSpaceCsaZeroMultiRound [Finite F] (K L₀ t : ℕ) :
    DiscreteMeasurableSpace (csaZeroMultiRoundSampleSpace F K L₀ t) :=
  ⟨fun s ↦ s.toFinite.measurableSet⟩

/-- Canonical uniform probability measure on `csaZeroMultiRoundSampleSpace F K L₀ t`. -/
irreducible_def csaZeroMultiRoundMeasure (K L₀ t : ℕ) :
    Measure (csaZeroMultiRoundSampleSpace F K L₀ t) :=
  (PMF.uniformFintype (csaZeroMultiRoundSampleSpace F K L₀ t)).toMeasure

instance instIsProbabilityMeasureCsaZeroMultiRoundMeasure (K L₀ t : ℕ) :
    IsProbabilityMeasure (csaZeroMultiRoundMeasure F K L₀ t) := by
  rw [csaZeroMultiRoundMeasure_def]
  exact PMF.toMeasure.isProbabilityMeasure _

/-- Multi-round $E = 0$ CSA `EpidemiologicalScheme` of message length $L = t \cdot L_0$ for
$K \ge 1$ users and $N = L_0 + 1$ servers. -/
def csaZeroMultiRoundScheme {K L₀ : ℕ} (hK : 1 ≤ K) (α : Fin (L₀ + (0 + 1)) → F) (ι : Fin L₀ → F)
    (hαι : ∀ n l, α n + ι l ≠ 0) (t : ℕ) :
    EpidemiologicalScheme F (csaZeroMultiRoundSampleSpace F K L₀ t)
      (csaZeroMultiRoundMeasure F K L₀ t) K (L₀ + (0 + 1)) 0 (t * L₀)
      (Fin t → F) (Fin t → (Fin L₀ → F) × F) (Fin t → Fin L₀ → Fin K → F)
      (Fin t → Fin L₀ → Fin K → F) (Fin t → F) where
  W := fun ω ↦ packMsg F (fun r ↦ (ω r).1)
  Z := fun ω k r ↦ if k = ⟨0, hK⟩ then (ω r).2.1 else 0
  D := fun k _ ω r ↦ ((ω r).1 k, if k = ⟨0, hK⟩ then (ω r).2.1 else 0)
  Z' := fun ω r ↦ (ω r).2.2
  Q := fun f n ω r ↦ csaQuery α ι f (ω r).2.2 n
  answerFn := fun n q d r ↦
    csaDelta α ι n * (d ⟨0, hK⟩ r).2 + ∑ l : Fin L₀, ∑ k : Fin K, (d k r).1 l * q r l k
  A := fun f n ω r ↦ csaZeroAnswer α ι (ω r).1 (ω r).2.1 f (ω r).2.2 n
  answer_eq := fun _ _ _ ↦ by
    funext r
    simp_rw [csaZeroAnswer_def, csaAnswer_def, csaServerStorage_apply, csaUpload_apply]
    simp only [ite_true, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  reconstruct := fun ans _ _ _ ↦ packVec F (fun r ↦ csaReconstruct α ι (fun n ↦ ans n r))
  msg_uniform := by
    let e : csaZeroMultiRoundSampleSpace F K L₀ t ≃
        (Fin K → Fin (t * L₀) → F) × ((Fin t → F) × (Fin t → Fin L₀ → Fin K → F)) :=
      { toFun := fun ω ↦ (packMsg F (fun r ↦ (ω r).1), (fun r ↦ (ω r).2.1, fun r ↦ (ω r).2.2))
        invFun := fun p r ↦ ((packMsg F).symm p.1 r, p.2.1 r, p.2.2 r)
        left_inv := fun ω ↦ by
          funext r
          have h1 : (packMsg F).symm (packMsg F (fun r' ↦ (ω r').1)) r = (ω r).1 :=
            congrFun ((packMsg F).symm_apply_apply fun r' ↦ (ω r').1) r
          exact Prod.ext h1 rfl
        right_inv := fun ⟨W, s, z'⟩ ↦ by
          refine Prod.ext ?_ rfl
          exact (packMsg F).apply_symm_apply W }
    rw [csaZeroMultiRoundMeasure_def]
    exact shannonEntropyRVReal_of_prod_equiv e fun _ ↦ rfl
  user_privacy_servers := fun S hS ↦ by
    have hSe : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hS)
    subst hSe
    have : Subsingleton (Fin K × ↥(∅ : Finset (Fin (L₀ + (0 + 1)))) →
        Fin t → (Fin L₀ → F) × F) :=
      ⟨fun a b ↦ funext fun p ↦ False.elim (Finset.notMem_empty _ p.2.2)⟩
    let D0 := fun (ω : csaZeroMultiRoundSampleSpace F K L₀ t)
        (p : Fin K × ↥(∅ : Finset (Fin (L₀ + (0 + 1))))) r ↦
      ((ω r).1 p.1, if p.1 = ⟨0, hK⟩ then (ω r).2.1 else 0)
    have h0 : qaryEntropy F D0 (csaZeroMultiRoundMeasure F K L₀ t) = 0 := by
      rw [qaryEntropy_def, shannonEntropyRVReal_def]
      have hle := shannonEntropyReal_le_log_card
        ((csaZeroMultiRoundMeasure F K L₀ t).map D0)
      rw [Fintype.card_unique, Nat.cast_one, Real.log_one] at hle
      have hnn := shannonEntropyReal_nonneg ((csaZeroMultiRoundMeasure F K L₀ t).map D0)
      rw [show shannonEntropyReal _ = 0 from le_antisymm hle hnn, zero_div]
    linarith [qaryMutualInfo_nonneg F D0
        (fun ω ↦ packMsg F (fun r ↦ (ω r).1)) (csaZeroMultiRoundMeasure F K L₀ t),
      qaryMutualInfo_eq_sub_qaryCondEntropy F D0
        (fun ω ↦ packMsg F (fun r ↦ (ω r).1)) (csaZeroMultiRoundMeasure F K L₀ t),
      qaryCondEntropy_nonneg F D0
        (fun ω ↦ packMsg F (fun r ↦ (ω r).1)) (csaZeroMultiRoundMeasure F K L₀ t)]
  upload_det := fun k ↦ by
    let g : (Fin (t * L₀) → F) × (Fin t → F) → Fin (L₀ + (0 + 1)) → Fin t → (Fin L₀ → F) × F :=
      fun p _ r ↦ (fun l ↦ p.1 (finProdFinEquiv (r, l)), p.2 r)
    have hcomp : (fun (ω : csaZeroMultiRoundSampleSpace F K L₀ t) (_ : Fin (L₀ + (0 + 1)))
        (r : Fin t) ↦ ((ω r).1 k, if k = ⟨0, hK⟩ then (ω r).2.1 else 0)) =
        g ∘ (fun ω ↦ (packMsg F (fun r ↦ (ω r).1) k,
          fun r ↦ if k = ⟨0, hK⟩ then (ω r).2.1 else 0)) := by
      funext ω _ r
      have hmsg : (fun l ↦ (packMsg F (fun r' ↦ (ω r').1)) k (finProdFinEquiv (r, l))) =
          (ω r).1 k := by
        funext l
        exact congrArg (fun p : Fin t × Fin L₀ ↦ (ω p.1).1 k p.2)
          (finProdFinEquiv.symm_apply_apply (r, l))
      exact Prod.ext hmsg.symm rfl
    rw [hcomp, qaryCondEntropy_comp_self]
  query_det := fun f n ↦ by
    let g : (Fin t → Fin L₀ → Fin K → F) → (Fin t → Fin L₀ → Fin K → F) :=
      fun z' r ↦ csaQuery α ι f (z' r) n
    have hcomp : (fun (ω : csaZeroMultiRoundSampleSpace F K L₀ t) r ↦
        csaQuery α ι f (ω r).2.2 n) = g ∘ (fun ω r ↦ (ω r).2.2) := rfl
    rw [hcomp, qaryCondEntropy_comp_self]
  msg_noise_query_indep := fun f ↦ by
    let U := fun (ω : csaZeroMultiRoundSampleSpace F K L₀ t) ↦
      (packMsg F (fun r ↦ (ω r).1),
        fun (k : Fin K) (r : Fin t) ↦ if k = ⟨0, hK⟩ then (ω r).2.1 else 0)
    let U0 := fun (ω : csaZeroMultiRoundSampleSpace F K L₀ t) ↦
      (packMsg F (fun r ↦ (ω r).1), fun r ↦ (ω r).2.1)
    let Z' := fun (ω : csaZeroMultiRoundSampleSpace F K L₀ t) r ↦ (ω r).2.2
    let QAll := fun (ω : csaZeroMultiRoundSampleSpace F K L₀ t) n r ↦ csaQuery α ι f (ω r).2.2 n
    let gU : (Fin K → Fin (t * L₀) → F) × (Fin t → F) →
        (Fin K → Fin (t * L₀) → F) × (Fin K → Fin t → F) :=
      fun p ↦ (p.1, fun (k : Fin K) (r : Fin t) ↦ if k = ⟨0, hK⟩ then p.2 r else 0)
    let e : csaZeroMultiRoundSampleSpace F K L₀ t ≃
        (((Fin K → Fin (t * L₀) → F) × (Fin t → F)) × (Fin t → Fin L₀ → Fin K → F)) × Unit :=
      { toFun := fun ω ↦ ((U0 ω, Z' ω), ())
        invFun := fun p r ↦ ((packMsg F).symm p.1.1.1 r, p.1.1.2 r, p.1.2 r)
        left_inv := fun ω ↦ by
          funext r
          have h1 : (packMsg F).symm (packMsg F (fun r' ↦ (ω r').1)) r = (ω r).1 :=
            congrFun ((packMsg F).symm_apply_apply fun r' ↦ (ω r').1) r
          exact Prod.ext h1 rfl
        right_inv := fun ⟨⟨⟨W, s⟩, z'⟩, ()⟩ ↦ by
          refine Prod.ext (Prod.ext (Prod.ext ?_ rfl) rfl) rfl
          exact (packMsg F).apply_symm_apply W }
    have hInd0 : qaryMutualInfo F U0 Z' (csaZeroMultiRoundMeasure F K L₀ t) = 0 := by
      rw [csaZeroMultiRoundMeasure_def]
      exact qaryMutualInfo_eq_zero_of_prod_equiv F e fun _ ↦ rfl
    have hU_eq : U = gU ∘ U0 := rfl
    have hUZ' : qaryMutualInfo F U Z' (csaZeroMultiRoundMeasure F K L₀ t) = 0 := by
      have h1 := qaryCondEntropy_le_comp_right F Z' U0 gU (csaZeroMultiRoundMeasure F K L₀ t)
      rw [← hU_eq] at h1
      linarith [qaryCondEntropy_le_qaryEntropy F Z' U (csaZeroMultiRoundMeasure F K L₀ t),
        qaryMutualInfo_eq_sub_qaryCondEntropy F Z' U0 (csaZeroMultiRoundMeasure F K L₀ t),
        qaryMutualInfo_eq_sub_qaryCondEntropy F U0 Z' (csaZeroMultiRoundMeasure F K L₀ t),
        qaryEntropy_prod_eq_left F U0 Z' (csaZeroMultiRoundMeasure F K L₀ t),
        qaryEntropy_prod_eq_right F U0 Z' (csaZeroMultiRoundMeasure F K L₀ t),
        qaryMutualInfo_eq_sub_qaryCondEntropy F Z' U (csaZeroMultiRoundMeasure F K L₀ t),
        qaryMutualInfo_eq_sub_qaryCondEntropy F U Z' (csaZeroMultiRoundMeasure F K L₀ t),
        qaryEntropy_prod_eq_left F U Z' (csaZeroMultiRoundMeasure F K L₀ t),
        qaryEntropy_prod_eq_right F U Z' (csaZeroMultiRoundMeasure F K L₀ t),
        qaryMutualInfo_nonneg F U Z' (csaZeroMultiRoundMeasure F K L₀ t)]
    let gQ : (Fin t → Fin L₀ → Fin K → F) →
        (Fin (L₀ + (0 + 1)) → Fin t → Fin L₀ → Fin K → F) := fun z' n r ↦ csaQuery α ι f (z' r) n
    have hQ_det : qaryCondEntropy F QAll Z' (csaZeroMultiRoundMeasure F K L₀ t) = 0 :=
      qaryCondEntropy_comp_self F gQ Z' (csaZeroMultiRoundMeasure F K L₀ t)
    linarith [qaryCondEntropy_add_det_right F (U := U) hQ_det,
      qaryMutualInfo_eq_sub_qaryCondEntropy F U (fun ω ↦ (QAll ω, Z' ω))
        (csaZeroMultiRoundMeasure F K L₀ t),
      qaryMutualInfo_eq_sub_qaryCondEntropy F U Z' (csaZeroMultiRoundMeasure F K L₀ t)]
  user_privacy_collector := fun f ↦ by
    let SStar : csaZeroMultiRoundSampleSpace F K L₀ t → Fin t → F := fun ω r ↦
      (ω r).2.1 + ∑ l : Fin L₀, ∑ k : Fin K, (ω r).1 k l * (ω r).2.2 l k
    let e : csaZeroMultiRoundSampleSpace F K L₀ t ≃
        ((Fin K → Fin (t * L₀) → F) × ((Fin t → F) × (Fin t → Fin L₀ → Fin K → F))) × Unit :=
      { toFun := fun ω ↦ ((packMsg F (fun r ↦ (ω r).1), (SStar ω, fun r ↦ (ω r).2.2)), ())
        invFun := fun p r ↦
          ((packMsg F).symm p.1.1 r,
            p.1.2.1 r - ∑ l : Fin L₀, ∑ k : Fin K, (packMsg F).symm p.1.1 r k l * p.1.2.2 r l k,
            p.1.2.2 r)
        left_inv := fun ω ↦ by
          funext r
          have h1 : (packMsg F).symm (packMsg F (fun r' ↦ (ω r').1)) r = (ω r).1 :=
            congrFun ((packMsg F).symm_apply_apply fun r' ↦ (ω r').1) r
          dsimp [SStar]
          refine Prod.ext h1 (Prod.ext ?_ rfl)
          rw [h1]
          ring
        right_inv := fun ⟨⟨W, s, z'⟩, ()⟩ ↦ by
          refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ rfl)) rfl
          · exact (packMsg F).apply_symm_apply W
          · funext r
            dsimp [SStar]
            ring }
    have hindep : qaryMutualInfo F
        (fun (ω : csaZeroMultiRoundSampleSpace F K L₀ t) ↦ packMsg F (fun r ↦ (ω r).1))
        (fun ω ↦ (SStar ω, fun r ↦ (ω r).2.2)) (csaZeroMultiRoundMeasure F K L₀ t) = 0 := by
      rw [csaZeroMultiRoundMeasure_def]
      exact qaryMutualInfo_eq_zero_of_prod_equiv F e fun _ ↦ rfl
    let gObs : (((Fin t → F) × (Fin t → Fin L₀ → Fin K → F)) × (Fin (t * L₀) → F)) →
        (Fin (L₀ + (0 + 1)) → Fin t → F) × (Fin (L₀ + (0 + 1)) → Fin t → Fin L₀ → Fin K → F) ×
          (Fin t → Fin L₀ → Fin K → F) := fun p ↦
      (fun n r ↦ csaDelta α ι n *
          ((Matrix.cauchyVandermonde α ι).mulVec
            (Fin.addCases ((packVec F).symm p.2 r) (fun _ ↦ p.1.1 r)) n),
        fun n r ↦ csaQuery α ι f (p.1.2 r) n, p.1.2)
    refine qaryCondMutualInfo_eq_zero_of_indep_det_mr F (linearCombMsg f) gObs hindep fun ω ↦ ?_
    dsimp [gObs]
    refine Prod.ext (funext fun n ↦ funext fun r ↦ ?_) rfl
    have hpack : (packVec F).symm (linearCombMsg f (packMsg F (fun r' ↦ (ω r').1))) r =
        linearCombMsg f (ω r).1 := by
      rw [linearCombMsg_packMsg]
      exact congrFun ((packVec F).symm_apply_apply _) r
    dsimp only
    rw [hpack]
    have hdiv := congrFun (csaZeroAnswer_div_csaDelta_eq_mulVec_cauchyVandermonde hαι
      (ω r).1 (ω r).2.1 f (ω r).2.2) n
    have hΔ : csaDelta α ι n ≠ 0 := csaDelta_ne_zero hαι n
    exact (div_left_inj₀ hΔ).mp (by rw [hdiv, mul_div_cancel_left₀ _ hΔ])
  collector_privacy_server := fun n f f' _ ↦ by
    let σ : csaZeroMultiRoundSampleSpace F K L₀ t ≃ csaZeroMultiRoundSampleSpace F K L₀ t :=
      { toFun := fun ω r ↦
          ((ω r).1, (ω r).2.1, fun l k ↦ (ω r).2.2 l k + (ι l + α n)⁻¹ * (f' k - f k))
        invFun := fun ω r ↦
          ((ω r).1, (ω r).2.1, fun l k ↦ (ω r).2.2 l k + (ι l + α n)⁻¹ * (f k - f' k))
        left_inv := fun ω ↦ by
          funext r; exact Prod.ext rfl (Prod.ext rfl (by funext l k; ring))
        right_inv := fun ω ↦ by
          funext r; exact Prod.ext rfl (Prod.ext rfl (by funext l k; ring)) }
    have hQ : ∀ (ω : csaZeroMultiRoundSampleSpace F K L₀ t) (r : Fin t),
        csaQuery α ι f (σ ω r).2.2 n = csaQuery α ι f' (ω r).2.2 n := fun ω r ↦ by
      funext l k; rw [csaQuery_apply, csaQuery_apply]; dsimp [σ]
      have ha : ι l + α n ≠ 0 := by rw [add_comm]; exact hαι n l
      field_simp; ring
    have hA : ∀ (ω : csaZeroMultiRoundSampleSpace F K L₀ t) (r : Fin t),
        csaZeroAnswer α ι (σ ω r).1 (σ ω r).2.1 f (σ ω r).2.2 n =
          csaZeroAnswer α ι (ω r).1 (ω r).2.1 f' (ω r).2.2 n := fun ω r ↦ by
      rw [csaZeroAnswer_def, csaAnswer_def, csaZeroAnswer_def, csaAnswer_def]
      simp_rw [hQ ω r]; rfl
    let g := fun (ω : csaZeroMultiRoundSampleSpace F K L₀ t) ↦
      (fun r ↦ csaZeroAnswer α ι (ω r).1 (ω r).2.1 f (ω r).2.2 n,
        fun r ↦ csaQuery α ι f (ω r).2.2 n, packMsg F (fun r ↦ (ω r).1))
    have hcomp : (fun (ω : csaZeroMultiRoundSampleSpace F K L₀ t) ↦
        (fun r ↦ csaZeroAnswer α ι (ω r).1 (ω r).2.1 f' (ω r).2.2 n,
          fun r ↦ csaQuery α ι f' (ω r).2.2 n, packMsg F (fun r ↦ (ω r).1))) = g ∘ σ := by
      funext ω; dsimp [g]
      refine Prod.ext (funext fun r ↦ (hA ω r).symm) (Prod.ext (funext fun r ↦ (hQ ω r).symm) rfl)
    rw [hcomp, csaZeroMultiRoundMeasure_def]
    exact (map_uniformFintype_comp_equiv σ g).symm

variable {F}

theorem csaZeroMultiRoundScheme_reconstructedMsg_eq {K L₀ : ℕ} (hK : 1 ≤ K)
    {α : Fin (L₀ + (0 + 1)) → F} {ι : Fin L₀ → F} (hαι : ∀ n l, α n + ι l ≠ 0)
    (hα : Function.Injective α) (hι : Function.Injective ι) (t : ℕ) (f : Fin K → F) :
    (csaZeroMultiRoundScheme F hK α ι hαι t).reconstructedMsg f =
      linearCombMsgRV f (csaZeroMultiRoundScheme F hK α ι hαι t).W := by
  funext ω
  rw [EpidemiologicalScheme.reconstructedMsg_def, linearCombMsgRV_apply]
  change packVec F (fun r ↦ csaReconstruct α ι
      (csaZeroAnswer α ι (ω r).1 (ω r).2.1 f (ω r).2.2)) =
    linearCombMsg f (packMsg F (fun r ↦ (ω r).1))
  rw [linearCombMsg_packMsg]
  congr 1
  funext r
  exact csaReconstruct_csaZeroAnswer hαι hα hι (ω r).1 (ω r).2.1 f (ω r).2.2

theorem csaZeroMultiRoundScheme_maxDecodingErrorProb_eq_zero {K L₀ : ℕ} (hK : 1 ≤ K)
    {α : Fin (L₀ + (0 + 1)) → F} {ι : Fin L₀ → F} (hαι : ∀ n l, α n + ι l ≠ 0)
    (hα : Function.Injective α) (hι : Function.Injective ι) (t : ℕ) :
    (csaZeroMultiRoundScheme F hK α ι hαι t).maxDecodingErrorProb = 0 := by
  refine (EpidemiologicalScheme.maxDecodingErrorProb_eq_zero_iff _).mpr fun f ↦ ?_
  change (csaZeroMultiRoundMeasure F K L₀ t).real
    {ω | (csaZeroMultiRoundScheme F hK α ι hαι t).reconstructedMsg f ω ≠
      linearCombMsgRV f (csaZeroMultiRoundScheme F hK α ι hαι t).W ω} = 0
  rw [csaZeroMultiRoundScheme_reconstructedMsg_eq hK hαι hα hι t f]
  simp

theorem le_csaZeroMultiRoundScheme_commRate {K L₀ : ℕ} (hK : 1 ≤ K) (hL₀ : 1 ≤ L₀)
    {α : Fin (L₀ + (0 + 1)) → F} {ι : Fin L₀ → F} (hαι : ∀ n l, α n + ι l ≠ 0)
    (hα : Function.Injective α) (hι : Function.Injective ι) {t : ℕ} (ht : 1 ≤ t)
    {f : Fin K → F} (hf : f ≠ 0) :
    (L₀ : ℝ) / ((L₀ + (0 + 1) : ℕ) : ℝ) ≤ (csaZeroMultiRoundScheme F hK α ι hαι t).commRate f := by
  let S := csaZeroMultiRoundScheme F hK α ι hαι t
  let P := csaZeroMultiRoundMeasure F K L₀ t
  let C : csaZeroMultiRoundSampleSpace F K L₀ t → PUnit.{1} := fun _ ↦ PUnit.unit
  have hCond_eq : ∀ {X : Type _} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
      (U : csaZeroMultiRoundSampleSpace F K L₀ t → X),
      qaryCondEntropy F U C P = qaryEntropy F U P := fun U ↦ by
    change condEntropyRVReal U C P / Real.log (Fintype.card F) =
      shannonEntropyRVReal U P / Real.log (Fintype.card F)
    rw [condEntropyRVReal_const_right PUnit.unit Measurable.of_discrete.aemeasurable]
  let recFn : (Fin (L₀ + (0 + 1)) → Fin t → F) → (Fin (t * L₀) → F) :=
    fun ans ↦ packVec F (fun r ↦ csaReconstruct α ι (fun n ↦ ans n r))
  have hcomp : linearCombMsgRV f S.W = recFn ∘ (fun ω n ↦ S.A f n ω) := by
    funext ω
    exact (congrFun (csaZeroMultiRoundScheme_reconstructedMsg_eq hK hαι hα hι t f) ω).symm
  have hle1 : qaryEntropy F (linearCombMsgRV f S.W) P ≤ qaryEntropy F (fun ω n ↦ S.A f n ω) P := by
    rw [← hCond_eq (linearCombMsgRV f S.W), ← hCond_eq (fun ω n ↦ S.A f n ω), hcomp]
    exact qaryCondEntropy_comp_left_le F recFn (fun ω n ↦ S.A f n ω) C P
  have hle2 : qaryEntropy F (fun ω n ↦ S.A f n ω) P ≤
      ∑ n : Fin (L₀ + (0 + 1)), qaryEntropy F (S.A f n) P := by
    rw [← hCond_eq (fun ω n ↦ S.A f n ω), ← qaryCondEntropy_subTuple_univ]
    refine (qaryCondEntropy_subTuple_le_sum F (S.A f) C P Finset.univ).trans_eq ?_
    exact Finset.sum_congr rfl fun n _ ↦ hCond_eq (S.A f n)
  have hlow : ((t * L₀ : ℕ) : ℝ) ≤ ∑ n : Fin (L₀ + (0 + 1)), qaryEntropy F (S.A f n) P := by
    linarith [qaryEntropy_linearCombMsgRV hf S.msg_uniform]
  have hhigh_single : ∀ n : Fin (L₀ + (0 + 1)), qaryEntropy F (S.A f n) P ≤ (t : ℝ) := fun n ↦ by
    change shannonEntropyRVReal (S.A f n) P / Real.log (Fintype.card F) ≤ (t : ℝ)
    rw [div_le_iff₀ (log_card_pos F)]
    have hle := shannonEntropyReal_le_log_card (P.map (S.A f n))
    have hlog : Real.log (Fintype.card (Fin t → F)) = (t : ℝ) * Real.log (Fintype.card F) := by
      rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow]
    rwa [← hlog]
  have hhigh : (∑ n : Fin (L₀ + (0 + 1)), qaryEntropy F (S.A f n) P) ≤
      ((L₀ + (0 + 1) : ℕ) : ℝ) * (t : ℝ) := by
    refine (Finset.sum_le_sum fun n _ ↦ hhigh_single n).trans_eq (by simp)
  have hL_pos : (0 : ℝ) < ((t * L₀ : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos (by omega) (by omega)
  have ht_ne : (t : ℝ) ≠ 0 := by exact_mod_cast (by omega : t ≠ 0)
  have hsum_pos : 0 < ∑ n : Fin (L₀ + (0 + 1)), qaryEntropy F (S.A f n) P :=
    lt_of_lt_of_le hL_pos hlow
  have heq : (L₀ : ℝ) / ((L₀ + (0 + 1) : ℕ) : ℝ) =
      ((t * L₀ : ℕ) : ℝ) / (((L₀ + (0 + 1) : ℕ) : ℝ) * (t : ℝ)) := by
    push_cast; rw [mul_comm (t : ℝ) (L₀ : ℝ), mul_div_mul_right _ _ ht_ne]
  rw [heq]
  exact div_le_div_of_nonneg_left hL_pos.le hsum_pos hhigh

end MultiRoundCSAZero

/-! ### 3. Operational Achievability and Capacity Lower Bound -/

section OperationalAchievability

private theorem isAchievableRate_csa_of_card_ge {F : Type*} [Field F] [Fintype F]
    [MeasurableSpace F] [MeasurableSingletonClass F] {K N E : ℕ}
    (hK : 1 ≤ K) (hEN : E + 1 < N) (hq : N + (N - E - 1) ≤ Fintype.card F) :
    IsAchievableRate F K N E (((N - E - 1 : ℕ) : ℝ) / (N : ℝ)) := by
  obtain ⟨L₀, rfl⟩ : ∃ L₀, N = L₀ + (E + 1) := ⟨N - E - 1, by omega⟩
  have hsub : L₀ + (E + 1) - E - 1 = L₀ := by omega
  have hL₀ : 1 ≤ L₀ := by omega
  rw [hsub] at hq ⊢
  obtain ⟨α, ι, hαι, hα, hι⟩ := exists_csa_nodes_and_poles (F := F) (N := L₀ + (E + 1)) (E := E)
    (by rwa [hsub])
  have hsub_eq : L₀ + (E + 1) - E - 1 = L₀ := hsub
  let ι' : Fin L₀ → F := fun l ↦ ι (l.cast hsub_eq.symm)
  have hαι' : ∀ n l, α n + ι' l ≠ 0 := fun n l ↦ hαι n (l.cast hsub_eq.symm)
  have hι' : Function.Injective ι' := fun l₁ l₂ h ↦ by
    have := hι h
    exact Fin.ext (by simpa using congrArg Fin.val this)
  rcases Nat.eq_zero_or_pos E with rfl | hE
  · refine ⟨by positivity, fun j ↦ (j + 1) * L₀, fun j ↦ ?_, ?_, ?_, ?_⟩
    · exact
        { Ω := csaZeroMultiRoundSampleSpace F K L₀ (j + 1)
          instMΩ := inferInstance
          instDΩ := ⟨fun s ↦ s.toFinite.measurableSet⟩
          P := csaZeroMultiRoundMeasure F K L₀ (j + 1)
          instP := inferInstance
          Noise := Fin (j + 1) → F
          instFNoise := inferInstance
          instMNoise := inferInstance
          instMSNoise := inferInstance
          Share := Fin (j + 1) → (Fin L₀ → F) × F
          instFShare := inferInstance
          instMShare := inferInstance
          instMSShare := inferInstance
          CollRand := Fin (j + 1) → Fin L₀ → Fin K → F
          instFCollRand := inferInstance
          instMCollRand := inferInstance
          instMSCollRand := inferInstance
          Query := Fin (j + 1) → Fin L₀ → Fin K → F
          instFQuery := inferInstance
          instMQuery := inferInstance
          instMSQuery := inferInstance
          Answer := Fin (j + 1) → F
          instFAnswer := inferInstance
          instMAnswer := inferInstance
          instMSAnswer := inferInstance
          scheme := csaZeroMultiRoundScheme F hK α ι' hαι' (j + 1) }
    · refine tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun j hj ↦ ?_⟩
      calc b ≤ j := hj
        _ ≤ j + 1 := Nat.le_succ j
        _ = (j + 1) * 1 := (Nat.mul_one _).symm
        _ ≤ (j + 1) * L₀ := Nat.mul_le_mul_left (j + 1) hL₀
    · have hzero : (fun j : ℕ ↦
          (csaZeroMultiRoundScheme F hK α ι' hαι' (j + 1)).maxDecodingErrorProb) =
          fun _ ↦ 0 :=
        funext fun j ↦
          csaZeroMultiRoundScheme_maxDecodingErrorProb_eq_zero hK hαι' hα hι' (j + 1)
      dsimp only
      rw [hzero]
      exact tendsto_const_nhds
    · intro j f hf
      exact le_csaZeroMultiRoundScheme_commRate hK hL₀ hαι' hα hι' (Nat.succ_pos j) hf
  · refine ⟨by positivity, fun j ↦ (j + 1) * L₀, fun j ↦ ?_, ?_, ?_, ?_⟩
    · exact
        { Ω := csaMultiRoundSampleSpace F K L₀ E (j + 1)
          instMΩ := inferInstance
          instDΩ := ⟨fun s ↦ s.toFinite.measurableSet⟩
          P := csaMultiRoundMeasure F K L₀ E (j + 1)
          instP := inferInstance
          Noise := Fin (j + 1) → Fin L₀ → Fin E → F
          instFNoise := inferInstance
          instMNoise := inferInstance
          instMSNoise := inferInstance
          Share := Fin (j + 1) → Fin L₀ → F
          instFShare := inferInstance
          instMShare := inferInstance
          instMSShare := inferInstance
          CollRand := Fin (j + 1) → Fin L₀ → Fin K → F
          instFCollRand := inferInstance
          instMCollRand := inferInstance
          instMSCollRand := inferInstance
          Query := Fin (j + 1) → Fin L₀ → Fin K → F
          instFQuery := inferInstance
          instMQuery := inferInstance
          instMSQuery := inferInstance
          Answer := Fin (j + 1) → F
          instFAnswer := inferInstance
          instMAnswer := inferInstance
          instMSAnswer := inferInstance
          scheme := csaMultiRoundScheme F hE α ι' hαι' hα (j + 1) }
    · refine tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun j hj ↦ ?_⟩
      calc b ≤ j := hj
        _ ≤ j + 1 := Nat.le_succ j
        _ = (j + 1) * 1 := (Nat.mul_one _).symm
        _ ≤ (j + 1) * L₀ := Nat.mul_le_mul_left (j + 1) hL₀
    · have hzero : (fun j : ℕ ↦
          (csaMultiRoundScheme F (K := K) hE α ι' hαι' hα (j + 1)).maxDecodingErrorProb) =
          fun _ ↦ 0 :=
        funext fun j ↦
          csaMultiRoundScheme_maxDecodingErrorProb_eq_zero (K := K) hE hαι' hα hι' (j + 1)
      dsimp only
      rw [hzero]
      exact tendsto_const_nhds
    · intro j f hf
      exact (le_csaMultiRoundScheme_commRate hL₀ hE hαι' hα hι' (Nat.succ_pos j) hf).1

/-- **Operational Achievability of $\frac{N - E - 1}{N}$** (Section III line 246, Section V):
for any finite field $F$ and any parameters $K, N, E$ with $E + 1 < N$, the rate
$\frac{N - E - 1}{N}$ is $\epsilon$-error achievable (constructed directly over $F$ when
$|F| \ge 2 N - E - 1$, and via a finite extension field $F'/F$ otherwise; with $E = 0$ handled
via a common server random scalar). -/
theorem isAchievableRate_csa.{u} {F : Type u} [Field F] [Fintype F]
    [MeasurableSpace F] [MeasurableSingletonClass F] {K N E : ℕ} (hEN : E + 1 < N) :
    IsAchievableRate.{u} F K N E (((N - E - 1 : ℕ) : ℝ) / (N : ℝ)) := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · let P0 : Measure ZeroUserUnit.{u} := (PMF.pure ZeroUserUnit.mk).toMeasure
    let inst0 : ∀ j : ℕ, SchemeInstance.{u} F 0 N E (j + 1) := fun j ↦
      { Ω := ZeroUserUnit.{u}
        instMΩ := inferInstance
        instDΩ := inferInstance
        P := P0
        instP := PMF.toMeasure.isProbabilityMeasure _
        Noise := ZeroUserUnit.{u}
        instFNoise := inferInstance
        instMNoise := inferInstance
        instMSNoise := inferInstance
        Share := ZeroUserUnit.{u}
        instFShare := inferInstance
        instMShare := inferInstance
        instMSShare := inferInstance
        CollRand := ZeroUserUnit.{u}
        instFCollRand := inferInstance
        instMCollRand := inferInstance
        instMSCollRand := inferInstance
        Query := ZeroUserUnit.{u}
        instFQuery := inferInstance
        instMQuery := inferInstance
        instMSQuery := inferInstance
        Answer := ZeroUserUnit.{u}
        instFAnswer := inferInstance
        instMAnswer := inferInstance
        instMSAnswer := inferInstance
        scheme :=
          { W := fun _ k ↦ Fin.elim0 k
            Z := fun _ k ↦ Fin.elim0 k
            D := fun _ _ _ ↦ ZeroUserUnit.mk
            Z' := fun _ ↦ ZeroUserUnit.mk
            Q := fun _ _ _ ↦ ZeroUserUnit.mk
            answerFn := fun _ _ _ ↦ ZeroUserUnit.mk
            A := fun _ _ _ ↦ ZeroUserUnit.mk
            answer_eq := fun _ _ _ ↦ rfl
            reconstruct := fun _ _ _ _ _ ↦ 0
            msg_uniform := by
              have : Subsingleton (Fin 0 → Fin (j + 1) → F) := inferInstance
              rw [shannonEntropyRVReal_def, Fintype.card_unique, Nat.cast_one, Real.log_one]
              have hle := shannonEntropyReal_le_log_card
                (P0.map (fun (_ : ZeroUserUnit.{u}) (k : Fin 0) ↦ (Fin.elim0 k : Fin (j + 1) → F)))
              rw [Fintype.card_unique, Nat.cast_one, Real.log_one] at hle
              exact le_antisymm hle (shannonEntropyReal_nonneg _)
            user_privacy_servers := fun S _ ↦ by
              have h0 : qaryEntropy F
                  (fun (_ : ZeroUserUnit.{u}) (_ : Fin 0 × ↥S) ↦ ZeroUserUnit.mk) P0 = 0 := by
                rw [qaryEntropy_def, shannonEntropyRVReal_def]
                have hle := shannonEntropyReal_le_log_card
                  (P0.map (fun (_ : ZeroUserUnit.{u}) (_ : Fin 0 × ↥S) ↦ ZeroUserUnit.mk))
                rw [Fintype.card_unique, Nat.cast_one, Real.log_one] at hle
                rw [show shannonEntropyReal _ = 0 from
                  le_antisymm hle (shannonEntropyReal_nonneg _), zero_div]
              linarith [qaryMutualInfo_nonneg F
                  (fun (_ : ZeroUserUnit.{u}) (_ : Fin 0 × ↥S) ↦ ZeroUserUnit.mk)
                  (fun (_ : ZeroUserUnit.{u}) (k : Fin 0) ↦ (Fin.elim0 k : Fin (j + 1) → F)) P0,
                qaryMutualInfo_eq_sub_qaryCondEntropy F
                  (fun (_ : ZeroUserUnit.{u}) (_ : Fin 0 × ↥S) ↦ ZeroUserUnit.mk)
                  (fun (_ : ZeroUserUnit.{u}) (k : Fin 0) ↦ (Fin.elim0 k : Fin (j + 1) → F)) P0,
                qaryCondEntropy_nonneg F
                  (fun (_ : ZeroUserUnit.{u}) (_ : Fin 0 × ↥S) ↦ ZeroUserUnit.mk)
                  (fun (_ : ZeroUserUnit.{u}) (k : Fin 0) ↦ (Fin.elim0 k : Fin (j + 1) → F)) P0]
            upload_det := fun k ↦ Fin.elim0 k
            query_det := fun _ _ ↦
              qaryCondEntropy_comp_self F (fun _ : ZeroUserUnit.{u} ↦ ZeroUserUnit.mk)
                (fun _ : ZeroUserUnit.{u} ↦ ZeroUserUnit.mk) P0
            msg_noise_query_indep := fun _ ↦ by
              have h0 : qaryEntropy F
                  (fun (_ : ZeroUserUnit.{u}) ↦ (fun k : Fin 0 ↦ (Fin.elim0 k : Fin (j + 1) → F),
                    fun k : Fin 0 ↦ (Fin.elim0 k : ZeroUserUnit.{u}))) P0 = 0 := by
                rw [qaryEntropy_def, shannonEntropyRVReal_def]
                have hle := shannonEntropyReal_le_log_card
                  (P0.map (fun (_ : ZeroUserUnit.{u}) ↦
                    (fun k : Fin 0 ↦ (Fin.elim0 k : Fin (j + 1) → F),
                      fun k : Fin 0 ↦ (Fin.elim0 k : ZeroUserUnit.{u}))))
                simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
                  pow_zero, mul_one, Nat.cast_one, Real.log_one] at hle
                rw [show shannonEntropyReal _ = 0 from
                  le_antisymm hle (shannonEntropyReal_nonneg _), zero_div]
              linarith [qaryMutualInfo_nonneg F
                  (fun (_ : ZeroUserUnit.{u}) ↦ (fun k : Fin 0 ↦ (Fin.elim0 k : Fin (j + 1) → F),
                    fun k : Fin 0 ↦ (Fin.elim0 k : ZeroUserUnit.{u})))
                  (fun (_ : ZeroUserUnit.{u}) ↦ (fun _ : Fin N ↦ ZeroUserUnit.mk,
                    ZeroUserUnit.mk)) P0,
                qaryMutualInfo_eq_sub_qaryCondEntropy F
                  (fun (_ : ZeroUserUnit.{u}) ↦ (fun k : Fin 0 ↦ (Fin.elim0 k : Fin (j + 1) → F),
                    fun k : Fin 0 ↦ (Fin.elim0 k : ZeroUserUnit.{u})))
                  (fun (_ : ZeroUserUnit.{u}) ↦ (fun _ : Fin N ↦ ZeroUserUnit.mk,
                    ZeroUserUnit.mk)) P0,
                qaryCondEntropy_nonneg F
                  (fun (_ : ZeroUserUnit.{u}) ↦ (fun k : Fin 0 ↦ (Fin.elim0 k : Fin (j + 1) → F),
                    fun k : Fin 0 ↦ (Fin.elim0 k : ZeroUserUnit.{u})))
                  (fun (_ : ZeroUserUnit.{u}) ↦ (fun _ : Fin N ↦ ZeroUserUnit.mk,
                    ZeroUserUnit.mk)) P0]
            user_privacy_collector := fun f ↦
              qaryCondMutualInfo_eq_zero_of_det_left F (by
                have h0 : qaryEntropy F
                    (fun (_ : ZeroUserUnit.{u}) (k : Fin 0) ↦ (Fin.elim0 k : Fin (j + 1) → F))
                    P0 = 0 := by
                  rw [qaryEntropy_def, shannonEntropyRVReal_def]
                  have hle := shannonEntropyReal_le_log_card
                    (P0.map (fun (_ : ZeroUserUnit.{u}) (k : Fin 0) ↦
                      (Fin.elim0 k : Fin (j + 1) → F)))
                  rw [Fintype.card_unique, Nat.cast_one, Real.log_one] at hle
                  rw [show shannonEntropyReal _ = 0 from
                    le_antisymm hle (shannonEntropyReal_nonneg _), zero_div]
                linarith [qaryCondEntropy_le_qaryEntropy F
                    (fun (_ : ZeroUserUnit.{u}) (k : Fin 0) ↦ (Fin.elim0 k : Fin (j + 1) → F))
                    (linearCombMsgRV f
                      (fun (_ : ZeroUserUnit.{u}) (k : Fin 0) ↦ (Fin.elim0 k : Fin (j + 1) → F)))
                    P0,
                  qaryCondEntropy_nonneg F
                    (fun (_ : ZeroUserUnit.{u}) (k : Fin 0) ↦ (Fin.elim0 k : Fin (j + 1) → F))
                    (linearCombMsgRV f
                      (fun (_ : ZeroUserUnit.{u}) (k : Fin 0) ↦ (Fin.elim0 k : Fin (j + 1) → F)))
                    P0])
            collector_privacy_server := fun _ f _ hli ↦
              False.elim (hli.ne_zero 0 (Subsingleton.elim f 0)) } }
    refine ⟨by positivity, fun j ↦ j + 1, inst0, ?_, ?_, ?_⟩
    · exact tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun j hj ↦ hj.trans (Nat.le_succ j)⟩
    · have hzero : ∀ j : ℕ, (inst0 j).scheme.maxDecodingErrorProb = 0 := fun j ↦
        (EpidemiologicalScheme.maxDecodingErrorProb_eq_zero_iff _).mpr fun f ↦ by
          change P0.real
              {ω | (0 : Fin (j + 1) → F) ≠ linearCombMsgRV f (fun _ k ↦ Fin.elim0 k) ω} = 0
          have heq : (0 : Fin (j + 1) → F) = linearCombMsg f (fun k ↦ Fin.elim0 k) := by
            ext l; rw [linearCombMsg_apply]; simp
          simp [linearCombMsgRV_apply, ← heq]
      simp_rw [hzero]
      exact tendsto_const_nhds
    · intro j f hf; exact False.elim (hf (Subsingleton.elim f 0))
  · obtain ⟨p, hp⟩ := CharP.exists F
    have : CharP F p := hp
    have : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
    let M : ℕ := N + (N - E - 1)
    let m : ℕ := M + 1
    have : NeZero m := ⟨Nat.succ_ne_zero M⟩
    let F' := FiniteField.Extension F p m
    have : Fintype F' := Fintype.ofFinite F'
    have hq_ext : M ≤ Fintype.card F' := by
      have hcard : Fintype.card F' = Fintype.card F ^ m := by
        rw [Fintype.card_eq_nat_card, FiniteField.natCard_extension, Fintype.card_eq_nat_card]
      rw [hcard]
      calc M ≤ 2 ^ M := Nat.lt_pow_self (by norm_num : 1 < 2) |>.le
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ M)
        _ ≤ Fintype.card F ^ m := Nat.pow_le_pow_left Fintype.one_lt_card m
    let instMSC : @MeasurableSingletonClass F' ⊤ :=
      @MeasurableSingletonClass.mk F' ⊤ (fun _ ↦ trivial)
    exact @isAchievableRate_of_algebra F _ _ _ _ F' _ _ ⊤ instMSC _ K N E _
      (@isAchievableRate_csa_of_card_ge F' _ _ ⊤ instMSC K N E hK hEN hq_ext)

/-- **Operational Capacity Lower Bound** (Section III line 246, Section V):
for any finite field $F$, $K \ge 1$, and $E + 1 < N$,
$\frac{N - E - 1}{N} \le C_F(K, N, E)$. -/
theorem le_capacity_of_lt.{u} {F : Type u} [Field F] [Fintype F]
    [MeasurableSpace F] [MeasurableSingletonClass F] {K N E : ℕ}
    (hK : 1 ≤ K) (hEN : E + 1 < N) :
    ((N - E - 1 : ℕ) : ℝ) / (N : ℝ) ≤ capacity.{u} F K N E := by
  have hbdd : BddAbove {R : ℝ | IsAchievableRate.{u} F K N E R} :=
    ⟨converseFiniteBound N E K, fun R hR ↦
      le_converseFiniteBound_of_isAchievableRate hK (by omega) hR⟩
  exact le_csSup hbdd (isAchievableRate_csa hEN)

end OperationalAchievability

end

end Papers.arxiv_2212_05914

end
