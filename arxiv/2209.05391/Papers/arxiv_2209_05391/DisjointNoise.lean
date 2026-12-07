module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Barber, Neil I. Gillespie, J. M.
   Taylor, "Post-selection-free preparation of high-quality physical qubits", arXiv:2209.05391v3,
   https://arxiv.org/abs/2209.05391v2, DOI: https://doi.org/10.22331/q-2023-05-04-994. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_05391.Performance

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Independent Distributions, Circuit Relabeling, and Disjoint-Block Factorization

Formalizes independent product input distributions (`indepDist`, `pOutIndep`), noisy-operation
relabeling (`mapNoisyOp`, `mapNoisyOps`), commutation and disjoint-block factorization
(`noisyOpStep_comm_of_disjoint`, `evalNoisyOps_filter_commute`, `evalNoisyOps_prod_split`),
marginalization along sum decompositions (`combine`, `marginal₁`, `sum_eq_marginal₁`), and
zero-idle filtering (`evalNoisyOps_toNoisyOps_zero_idle`).

## Main declarations

- `Papers.«arxiv-2209.05391».indepDist`, `Papers.«arxiv-2209.05391».pOutIndep`
- `Papers.«arxiv-2209.05391».mapNoisyOp`, `Papers.«arxiv-2209.05391».mapNoisyOps`
- `Papers.«arxiv-2209.05391».noisyOpStep_comm_of_disjoint`,
  `Papers.«arxiv-2209.05391».evalNoisyOps_filter_commute`
- `Papers.«arxiv-2209.05391».sumLeftEmbed`, `Papers.«arxiv-2209.05391».sumRightEmbed`,
  `Papers.«arxiv-2209.05391».evalNoisyOps_prod_split`

## Source correspondence

- `purification.tex` (`arXiv:2209.05391`):
  - Section 2.1 (`sec:error-model`, lines 217–249): independent preparation probabilities
    `indepDist` and disjoint-support gate/idle commutation.
  - Section 4.1 (`sec:noisy-gates`, line 826): factorization across composed `(3, 1, 1)` blocks.
-/

public section

namespace Papers.arxiv_2209_05391

/-! ### Independent product distributions and relabeled noisy operations -/

/-- Product distribution on `ι → ZMod 2` with independent qubit bit-flip probabilities `ps i`. -/
noncomputable def indepDist {ι : Type*} [Fintype ι] (ps : ι → ℝ) (x : ι → ZMod 2) : ℝ :=
  ∏ i : ι, if x i = 0 then 1 - ps i else ps i

theorem indepDist_def {ι : Type*} [Fintype ι] (ps : ι → ℝ) :
    indepDist ps = fun x : ι → ZMod 2 ↦ ∏ i : ι, if x i = 0 then 1 - ps i else ps i := by rfl

@[simp] theorem indepDist_apply {ι : Type*} [Fintype ι] (ps : ι → ℝ) (x : ι → ZMod 2) :
    indepDist ps x = ∏ i : ι, if x i = 0 then 1 - ps i else ps i := by rfl

theorem indepDist_const {ι : Type*} [Fintype ι] (p₀ : ℝ) :
    indepDist (fun _ : ι ↦ p₀) = initDist p₀ := by
  ext x; rw [indepDist_apply, initDist_eq_prod]

theorem sum_indepDist_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι] (ps : ι → ℝ) :
    ∑ x : ι → ZMod 2, indepDist ps x = 1 := by
  simp_rw [indepDist_apply]
  rw [← Fintype.prod_sum (fun (i : ι) (b : ZMod 2) ↦ if b = 0 then 1 - ps i else ps i)]
  have hsingle : ∀ i : ι, (∑ b : ZMod 2, if b = 0 then 1 - ps i else ps i) = 1 := fun i ↦ by
    rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide, Finset.sum_pair (by decide)]
    simp
  simp [hsingle]

/-- Expected output error rate per nominated qubit starting from independent input error rates
`ps : ι → ℝ`. -/
noncomputable def pOutIndep {ι : Type*} [Fintype ι] [DecidableEq ι] (K : Finset ι)
    (ops : List (NoisyOp ι)) (ps : ι → ℝ) (pI pC pT : ℝ) : ℝ :=
  (∑ x : ι → ZMod 2,
    evalNoisyOps ops pI pC pT (indepDist ps) x * (outputErrorWeight K x : ℝ)) / K.card

theorem pOutIndep_def {ι : Type*} [Fintype ι] [DecidableEq ι] (K : Finset ι)
    (ops : List (NoisyOp ι)) (ps : ι → ℝ) (pI pC pT : ℝ) :
    pOutIndep K ops ps pI pC pT =
      (∑ x : ι → ZMod 2,
        evalNoisyOps ops pI pC pT (indepDist ps) x * (outputErrorWeight K x : ℝ)) /
          K.card := by rfl

@[simp] theorem pOutIndep_const {ι : Type*} [Fintype ι] [DecidableEq ι] (K : Finset ι)
    (ops : List (NoisyOp ι)) (p₀ pI pC pT : ℝ) :
    pOutIndep K ops (fun _ ↦ p₀) pI pC pT = pOut K ops p₀ pI pC pT := by
  rw [pOutIndep_def, pOut_def, indepDist_const]

/-- Relabel a noisy operation along a qubit embedding `f : α ↪ β`. -/
@[expose] def mapNoisyOp {α β : Type*} (f : α ↪ β) : NoisyOp α → NoisyOp β
  | .idle q => .idle (f q)
  | .gate g => .gate (mapGate f g)

theorem mapNoisyOp_def {α β : Type*} (f : α ↪ β) :
    mapNoisyOp f = fun op ↦ match op with
      | .idle q => .idle (f q)
      | .gate g => .gate (mapGate f g) := rfl

@[simp] theorem mapNoisyOp_idle {α β : Type*} (f : α ↪ β) (q : α) :
    mapNoisyOp f (.idle q) = .idle (f q) := rfl

@[simp] theorem mapNoisyOp_gate {α β : Type*} (f : α ↪ β) (g : Gate α) :
    mapNoisyOp f (.gate g) = .gate (mapGate f g) := rfl

/-- Relabel a list of noisy operations along `f : α ↪ β`. -/
@[expose] def mapNoisyOps {α β : Type*} (f : α ↪ β) (ops : List (NoisyOp α)) :
    List (NoisyOp β) :=
  ops.map (mapNoisyOp f)

theorem mapNoisyOps_def {α β : Type*} (f : α ↪ β) (ops : List (NoisyOp α)) :
    mapNoisyOps f ops = ops.map (mapNoisyOp f) := rfl

@[simp] theorem mapNoisyOp_support {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α ↪ β) (op : NoisyOp α) :
    (mapNoisyOp f op).support = op.support.map f := by
  cases op with
  | idle q => simp [mapNoisyOp]
  | gate g => simp [mapNoisyOp]

@[simp] theorem mapNoisyOp_errorProb {α β : Type*} (f : α ↪ β) (op : NoisyOp α)
    (pI pC pT : ℝ) : (mapNoisyOp f op).errorProb pI pC pT = op.errorProb pI pC pT := by
  cases op with
  | idle _ => rfl
  | gate g => cases g <;> rfl

@[simp] theorem mapNoisyOps_nil {α β : Type*} (f : α ↪ β) : mapNoisyOps f [] = [] := rfl

@[simp] theorem mapNoisyOps_cons {α β : Type*} (f : α ↪ β) (op : NoisyOp α)
    (ops : List (NoisyOp α)) :
    mapNoisyOps f (op :: ops) = mapNoisyOp f op :: mapNoisyOps f ops := rfl

@[simp] theorem mapNoisyOps_append {α β : Type*} (f : α ↪ β) (ops₁ ops₂ : List (NoisyOp α)) :
    mapNoisyOps f (ops₁ ++ ops₂) = mapNoisyOps f ops₁ ++ mapNoisyOps f ops₂ := by
  simp [mapNoisyOps]

private lemma opPerm_inv {ι : Type*} [DecidableEq ι] (op : NoisyOp ι) :
    op.perm.symm = op.perm := by
  cases op with
  | idle _ => rfl
  | gate g => rw [NoisyOp.perm_gate, ← Equiv.Perm.inv_def, gatePerm_inv]

private lemma opPerm_add_suppSub {ι : Type*} [Fintype ι] [DecidableEq ι]
    (op : NoisyOp ι) {Q : Finset ι} (hd : Disjoint op.support Q) {v : ι → ZMod 2}
    (hv : v ∈ suppSub Q) (x : ι → ZMod 2) :
    op.perm (x + v) = op.perm x + v := by
  have hv0 : ∀ i ∈ op.support, v i = 0 := fun i hi ↦
    mem_suppSub_iff.mp hv i (Finset.disjoint_left.mp hd hi)
  cases op with
  | idle _ => rfl
  | gate g =>
    cases g with
    | cnot c t h =>
      have hvc : v c = 0 := hv0 c (by simp)
      have hvt : v t = 0 := hv0 t (by simp)
      ext i; by_cases hi : i = t
      · subst hi; simp [hvc, hvt]
      · simp [Function.update_of_ne hi]
    | toffoli c₁ c₂ t h₁₂ h₁ h₂ =>
      have hv1 : v c₁ = 0 := hv0 c₁ (by simp)
      have hv2 : v c₂ = 0 := hv0 c₂ (by simp)
      have hvt : v t = 0 := hv0 t (by simp)
      ext i; by_cases hi : i = t
      · subst hi; simp [hv1, hv2, hvt]
      · simp [Function.update_of_ne hi]

private lemma opPerm_comm_of_disjoint {ι : Type*} [DecidableEq ι]
    {op₁ op₂ : NoisyOp ι} (hd : Disjoint op₁.support op₂.support) :
    Commute op₁.perm op₂.perm := by
  cases op₁ with
  | idle _ => simp [Commute, SemiconjBy]
  | gate g₁ => cases op₂ with
    | idle _ => simp [Commute, SemiconjBy]
    | gate g₂ => exact gatePerm_commute_of_disjoint hd

/-- Two noisy operations with disjoint supports commute under `noisyOpStep`. -/
theorem noisyOpStep_comm_of_disjoint {ι : Type*} [Fintype ι] [DecidableEq ι]
    {op₁ op₂ : NoisyOp ι} (hd : Disjoint op₁.support op₂.support) (pI pC pT : ℝ)
    (μ : (ι → ZMod 2) → ℝ) :
    noisyOpStep op₁ pI pC pT (noisyOpStep op₂ pI pC pT μ) =
      noisyOpStep op₂ pI pC pT (noisyOpStep op₁ pI pC pT μ) := by
  ext x
  have h1 : ∀ u ∈ suppSub op₁.support, op₂.perm (x + u) = op₂.perm x + u := fun u hu ↦
    opPerm_add_suppSub op₂ hd.symm hu x
  have h2 : ∀ v ∈ suppSub op₂.support, op₁.perm (x + v) = op₁.perm x + v := fun v hv ↦
    opPerm_add_suppSub op₁ hd hv x
  have hperm : op₂.perm (op₁.perm x) = op₁.perm (op₂.perm x) :=
    congrFun (congrArg DFunLike.coe (opPerm_comm_of_disjoint hd).symm.eq) x
  simp only [noisyOpStep_apply, depolarizeStep_apply, opPerm_inv]
  have hs1 : ∑ u ∈ suppSub op₁.support, μ (op₂.perm (x + u)) =
      ∑ u ∈ suppSub op₁.support, μ (op₂.perm x + u) :=
    Finset.sum_congr rfl fun u hu ↦ by rw [h1 u hu]
  have hs2 : ∑ v ∈ suppSub op₂.support, μ (op₁.perm (x + v)) =
      ∑ v ∈ suppSub op₂.support, μ (op₁.perm x + v) :=
    Finset.sum_congr rfl fun v hv ↦ by rw [h2 v hv]
  have hs12 : ∑ u ∈ suppSub op₁.support, ∑ v ∈ suppSub op₂.support, μ (x + u + v) =
      ∑ v ∈ suppSub op₂.support, ∑ u ∈ suppSub op₁.support, μ (x + v + u) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ by
      rw [add_assoc x u v, add_comm u v, ← add_assoc]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hs1, hs2, hs12, hperm]
  ring

private lemma evalNoisyOps_comm_list {ι : Type*} [Fintype ι] [DecidableEq ι]
    (op : NoisyOp ι) (ops : List (NoisyOp ι))
    (hd : ∀ op' ∈ ops, Disjoint op.support op'.support) (pI pC pT : ℝ)
    (μ : (ι → ZMod 2) → ℝ) :
    evalNoisyOps (op :: ops) pI pC pT μ = evalNoisyOps (ops ++ [op]) pI pC pT μ := by
  induction ops generalizing μ with
  | nil => rfl
  | cons op' ops ih =>
    simp only [List.cons_append, evalNoisyOps_cons]
    rw [noisyOpStep_comm_of_disjoint (hd op' List.mem_cons_self).symm, ← evalNoisyOps_cons]
    exact ih (fun a ha ↦ hd a (List.mem_cons_of_mem _ ha)) (noisyOpStep op' pI pC pT μ)

/-- Reorder `evalNoisyOps` by moving all operations satisfying predicate `p` to the front whenever
`p`-true operations have disjoint support from `p`-false operations. -/
theorem evalNoisyOps_filter_commute {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : NoisyOp ι → Bool) (ops : List (NoisyOp ι))
    (hd : ∀ a ∈ ops, ∀ b ∈ ops, p a = true → p b = false → Disjoint a.support b.support)
    (pI pC pT : ℝ) (μ : (ι → ZMod 2) → ℝ) :
    evalNoisyOps ops pI pC pT μ =
      evalNoisyOps (ops.filter p ++ ops.filter fun op ↦ !p op) pI pC pT μ := by
  induction ops generalizing μ with
  | nil => rfl
  | cons op ops ih =>
    have hd' : ∀ a ∈ ops, ∀ b ∈ ops,
        p a = true → p b = false → Disjoint a.support b.support :=
      fun a ha b hb ↦ hd a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)
    simp only [List.filter_cons, evalNoisyOps_cons]
    cases hp : p op
    · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true]
      rw [ih hd', evalNoisyOps_append]
      have hcomm := evalNoisyOps_comm_list op (ops.filter p) (fun a ha ↦ by
        rw [List.mem_filter] at ha
        exact (hd a (List.mem_cons_of_mem _ ha.1) op List.mem_cons_self ha.2 hp).symm)
        pI pC pT μ
      calc evalNoisyOps (ops.filter fun op ↦ !p op) pI pC pT
            (evalNoisyOps (ops.filter p) pI pC pT (noisyOpStep op pI pC pT μ))
          = evalNoisyOps (ops.filter fun op ↦ !p op) pI pC pT
              (evalNoisyOps (op :: ops.filter p) pI pC pT μ) := by rw [evalNoisyOps_cons]
        _ = evalNoisyOps (ops.filter fun op ↦ !p op) pI pC pT
              (evalNoisyOps (ops.filter p ++ [op]) pI pC pT μ) := by rw [hcomm]
        _ = evalNoisyOps ((ops.filter p ++ [op]) ++ ops.filter fun op ↦ !p op) pI pC pT μ :=
              (evalNoisyOps_append (ops.filter p ++ [op])
                (ops.filter fun op ↦ !p op) pI pC pT μ).symm
        _ = evalNoisyOps (ops.filter p ++ op :: ops.filter fun op ↦ !p op) pI pC pT μ := by
              simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.cons_append,
        evalNoisyOps_cons]
      exact ih hd' (noisyOpStep op pI pC pT μ)

/-- Left-factor embedding induced by a sum decomposition `e : α₁ ⊕ α₂ ≃ β`. -/
@[expose] def sumLeftEmbed {α₁ α₂ β : Type*} (e : α₁ ⊕ α₂ ≃ β) : α₁ ↪ β :=
  ⟨e ∘ Sum.inl, e.injective.comp Sum.inl_injective⟩

theorem sumLeftEmbed_def {α₁ α₂ β : Type*} (e : α₁ ⊕ α₂ ≃ β) :
    sumLeftEmbed e = ⟨e ∘ Sum.inl, e.injective.comp Sum.inl_injective⟩ := rfl

@[simp] theorem sumLeftEmbed_apply {α₁ α₂ β : Type*} (e : α₁ ⊕ α₂ ≃ β) (a : α₁) :
    sumLeftEmbed e a = e (Sum.inl a) := rfl

/-- Right-factor embedding induced by a sum decomposition `e : α₁ ⊕ α₂ ≃ β`. -/
@[expose] def sumRightEmbed {α₁ α₂ β : Type*} (e : α₁ ⊕ α₂ ≃ β) : α₂ ↪ β :=
  ⟨e ∘ Sum.inr, e.injective.comp Sum.inr_injective⟩

theorem sumRightEmbed_def {α₁ α₂ β : Type*} (e : α₁ ⊕ α₂ ≃ β) :
    sumRightEmbed e = ⟨e ∘ Sum.inr, e.injective.comp Sum.inr_injective⟩ := rfl

@[simp] theorem sumRightEmbed_apply {α₁ α₂ β : Type*} (e : α₁ ⊕ α₂ ≃ β) (a : α₂) :
    sumRightEmbed e a = e (Sum.inr a) := rfl

/-- Glue two sub-register vectors `u : α₁ → ZMod 2` and `w : α₂ → ZMod 2` along
`e : α₁ ⊕ α₂ ≃ β`. -/
@[expose] def sumCombine {α₁ α₂ β : Type*} (e : α₁ ⊕ α₂ ≃ β)
    (u : α₁ → ZMod 2) (w : α₂ → ZMod 2) : β → ZMod 2 :=
  fun b ↦ match e.symm b with | .inl a₁ => u a₁ | .inr a₂ => w a₂

@[simp] theorem sumCombine_comp_left {α₁ α₂ β : Type*} (e : α₁ ⊕ α₂ ≃ β)
    (u : α₁ → ZMod 2) (w : α₂ → ZMod 2) :
    sumCombine e u w ∘ sumLeftEmbed e = u := by
  ext a₁; simp [sumCombine]

@[simp] theorem sumCombine_comp_right {α₁ α₂ β : Type*} (e : α₁ ⊕ α₂ ≃ β)
    (u : α₁ → ZMod 2) (w : α₂ → ZMod 2) :
    sumCombine e u w ∘ sumRightEmbed e = w := by
  ext a₂; simp [sumCombine]

theorem sumCombine_self {α₁ α₂ β : Type*} (e : α₁ ⊕ α₂ ≃ β) (x : β → ZMod 2) :
    sumCombine e (x ∘ sumLeftEmbed e) (x ∘ sumRightEmbed e) = x := by
  ext b; dsimp [sumCombine]
  rcases h : e.symm b with a₁ | a₂
  · have hb : e (Sum.inl a₁) = b := by rw [← h, e.apply_symm_apply]
    simp [hb]
  · have hb : e (Sum.inr a₂) = b := by rw [← h, e.apply_symm_apply]
    simp [hb]

private lemma sumCombine_add_left {α₁ α₂ β : Type*} (e : α₁ ⊕ α₂ ≃ β)
    (u v : α₁ → ZMod 2) (w : α₂ → ZMod 2) :
    sumCombine e (u + v) w = sumCombine e u w + sumCombine e v 0 := by
  ext b; dsimp [sumCombine]; cases e.symm b <;> simp

private lemma sumCombine_add_right {α₁ α₂ β : Type*} (e : α₁ ⊕ α₂ ≃ β)
    (u : α₁ → ZMod 2) (w v : α₂ → ZMod 2) :
    sumCombine e u (w + v) = sumCombine e u w + sumCombine e 0 v := by
  ext b; dsimp [sumCombine]; cases e.symm b <;> simp

private lemma mapNoisyOp_perm_left {α₁ α₂ β : Type*} [DecidableEq α₁] [DecidableEq β]
    (e : α₁ ⊕ α₂ ≃ β) (op : NoisyOp α₁) (u : α₁ → ZMod 2) (w : α₂ → ZMod 2) :
    (mapNoisyOp (sumLeftEmbed e) op).perm (sumCombine e u w) = sumCombine e (op.perm u) w := by
  cases op with
  | idle _ => rfl
  | gate g =>
    ext b; dsimp [mapNoisyOp]
    have hcomp := congrFun (gatePerm_mapGate_apply_comp (sumLeftEmbed e) g (sumCombine e u w))
    rcases h : e.symm b with a₁ | a₂
    · have hb : e (Sum.inl a₁) = b := by rw [← h, e.apply_symm_apply]
      rw [← hb]
      dsimp [sumCombine]
      rw [e.symm_apply_apply]
      simpa [sumCombine_comp_left] using hcomp a₁
    · have hnot : b ∉ Set.range (sumLeftEmbed e) := by
        rintro ⟨a₁, ha₁⟩; have heq := congrArg e.symm ha₁
        dsimp [sumLeftEmbed] at heq
        rw [e.symm_apply_apply] at heq; exact absurd (heq.trans h) (by simp)
      rw [gatePerm_mapGate_apply_of_notMem_range _ _ _ hnot]
      dsimp [sumCombine]; rw [h]

private lemma mapNoisyOp_perm_right {α₁ α₂ β : Type*} [DecidableEq α₂] [DecidableEq β]
    (e : α₁ ⊕ α₂ ≃ β) (op : NoisyOp α₂) (u : α₁ → ZMod 2) (w : α₂ → ZMod 2) :
    (mapNoisyOp (sumRightEmbed e) op).perm (sumCombine e u w) = sumCombine e u (op.perm w) := by
  cases op with
  | idle _ => rfl
  | gate g =>
    ext b; dsimp [mapNoisyOp]
    have hcomp := congrFun (gatePerm_mapGate_apply_comp (sumRightEmbed e) g (sumCombine e u w))
    rcases h : e.symm b with a₁ | a₂
    · have hnot : b ∉ Set.range (sumRightEmbed e) := by
        rintro ⟨a₂, ha₂⟩; have heq := congrArg e.symm ha₂
        dsimp [sumRightEmbed] at heq
        rw [e.symm_apply_apply] at heq; exact absurd (heq.trans h) (by simp)
      rw [gatePerm_mapGate_apply_of_notMem_range _ _ _ hnot]
      dsimp [sumCombine]; rw [h]
    · have hb : e (Sum.inr a₂) = b := by rw [← h, e.apply_symm_apply]
      rw [← hb]
      dsimp [sumCombine]
      rw [e.symm_apply_apply]
      simpa [sumCombine_comp_right] using hcomp a₂

private lemma suppSub_map_left {α₁ α₂ β : Type*} [Fintype α₁] [Fintype β] [DecidableEq α₁]
    [DecidableEq β] (e : α₁ ⊕ α₂ ≃ β) (Q : Finset α₁) :
    suppSub (Q.map (sumLeftEmbed e)) = (suppSub Q).image (fun v ↦ sumCombine e v 0) := by
  ext v; simp only [mem_suppSub_iff, Finset.mem_image, Finset.mem_map]
  constructor
  · intro hv
    refine ⟨v ∘ sumLeftEmbed e, fun a₁ ha₁ ↦ hv _ (by
      rintro ⟨a', ha', haeq⟩; exact ha₁ ((sumLeftEmbed e).injective haeq ▸ ha')), ?_⟩
    ext b; dsimp [sumCombine]
    rcases h : e.symm b with a₁ | a₂
    · have hb : e (Sum.inl a₁) = b := by rw [← h, e.apply_symm_apply]
      dsimp [sumLeftEmbed]; rw [hb]
    · have hb : e (Sum.inr a₂) = b := by rw [← h, e.apply_symm_apply]
      symm
      refine hv b ?_
      rintro ⟨a', _, ha'⟩
      dsimp [sumLeftEmbed] at ha'
      exact absurd (hb ▸ ha') (fun h' ↦ by cases e.injective h')
  · rintro ⟨w, hw, rfl⟩ b hb
    dsimp [sumCombine]; rcases h : e.symm b with a₁ | a₂
    · exact hw a₁ fun ha₁ ↦ hb ⟨a₁, ha₁, by rw [sumLeftEmbed_apply, ← h, e.apply_symm_apply]⟩
    · rfl

private lemma suppSub_map_right {α₁ α₂ β : Type*} [Fintype α₂] [Fintype β] [DecidableEq α₂]
    [DecidableEq β] (e : α₁ ⊕ α₂ ≃ β) (Q : Finset α₂) :
    suppSub (Q.map (sumRightEmbed e)) = (suppSub Q).image (fun v ↦ sumCombine e 0 v) := by
  ext v; simp only [mem_suppSub_iff, Finset.mem_image, Finset.mem_map]
  constructor
  · intro hv
    refine ⟨v ∘ sumRightEmbed e, fun a₂ ha₂ ↦ hv _ (by
      rintro ⟨a', ha', haeq⟩; exact ha₂ ((sumRightEmbed e).injective haeq ▸ ha')), ?_⟩
    ext b; dsimp [sumCombine]
    rcases h : e.symm b with a₁ | a₂
    · have hb : e (Sum.inl a₁) = b := by rw [← h, e.apply_symm_apply]
      symm
      refine hv b ?_
      rintro ⟨a', _, ha'⟩
      dsimp [sumRightEmbed] at ha'
      exact absurd (hb ▸ ha') (fun h' ↦ by cases e.injective h')
    · have hb : e (Sum.inr a₂) = b := by rw [← h, e.apply_symm_apply]
      dsimp [sumRightEmbed]; rw [hb]
  · rintro ⟨w, hw, rfl⟩ b hb
    dsimp [sumCombine]; rcases h : e.symm b with a₁ | a₂
    · rfl
    · exact hw a₂ fun ha₂ ↦ hb ⟨a₂, ha₂, by rw [sumRightEmbed_apply, ← h, e.apply_symm_apply]⟩

private lemma sumCombine_left_inj {α₁ α₂ β : Type*} (e : α₁ ⊕ α₂ ≃ β) (w : α₂ → ZMod 2) :
    Function.Injective (fun u : α₁ → ZMod 2 ↦ sumCombine e u w) := fun _ _ h ↦ by
  have := congrArg (· ∘ sumLeftEmbed e) h
  simpa [sumCombine_comp_left] using this

private lemma sumCombine_right_inj {α₁ α₂ β : Type*} (e : α₁ ⊕ α₂ ≃ β) (u : α₁ → ZMod 2) :
    Function.Injective (fun w : α₂ → ZMod 2 ↦ sumCombine e u w) := fun _ _ h ↦ by
  have := congrArg (· ∘ sumRightEmbed e) h
  simpa [sumCombine_comp_right] using this

private lemma noisyOpStep_prod_left {α₁ α₂ β : Type*} [Fintype α₁] [Fintype β]
    [DecidableEq α₁] [DecidableEq β] (e : α₁ ⊕ α₂ ≃ β) (op : NoisyOp α₁)
    (pI pC pT : ℝ) (μ₁ : (α₁ → ZMod 2) → ℝ) (μ₂ : (α₂ → ZMod 2) → ℝ) (x : β → ZMod 2) :
    noisyOpStep (mapNoisyOp (sumLeftEmbed e) op) pI pC pT
        (fun y ↦ μ₁ (y ∘ sumLeftEmbed e) * μ₂ (y ∘ sumRightEmbed e)) x =
      noisyOpStep op pI pC pT μ₁ (x ∘ sumLeftEmbed e) * μ₂ (x ∘ sumRightEmbed e) := by
  rw [noisyOpStep_apply, noisyOpStep_apply, depolarizeStep_apply, depolarizeStep_apply,
    opPerm_inv, opPerm_inv, mapNoisyOp_support, mapNoisyOp_errorProb, Finset.card_map,
    suppSub_map_left, Finset.sum_image (fun a _ b _ h ↦ sumCombine_left_inj e 0 h)]
  have hx := sumCombine_self e x
  have hperm : (mapNoisyOp (sumLeftEmbed e) op).perm x =
      sumCombine e (op.perm (x ∘ sumLeftEmbed e)) (x ∘ sumRightEmbed e) := by
    conv_lhs => rw [← hx]
    exact mapNoisyOp_perm_left e op _ _
  rw [hperm, sumCombine_comp_left, sumCombine_comp_right]
  have hsum : ∑ v ∈ suppSub op.support,
        μ₁ ((x + sumCombine e v 0) ∘ sumLeftEmbed e) *
          μ₂ ((x + sumCombine e v 0) ∘ sumRightEmbed e) =
      (∑ v ∈ suppSub op.support, μ₁ (x ∘ sumLeftEmbed e + v)) * μ₂ (x ∘ sumRightEmbed e) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    conv_lhs =>
      rw [← hx, ← sumCombine_add_left, sumCombine_comp_left, sumCombine_comp_right]
  rw [hsum]; ring

private lemma noisyOpStep_prod_right {α₁ α₂ β : Type*} [Fintype α₂] [Fintype β]
    [DecidableEq α₂] [DecidableEq β] (e : α₁ ⊕ α₂ ≃ β) (op : NoisyOp α₂)
    (pI pC pT : ℝ) (μ₁ : (α₁ → ZMod 2) → ℝ) (μ₂ : (α₂ → ZMod 2) → ℝ) (x : β → ZMod 2) :
    noisyOpStep (mapNoisyOp (sumRightEmbed e) op) pI pC pT
        (fun y ↦ μ₁ (y ∘ sumLeftEmbed e) * μ₂ (y ∘ sumRightEmbed e)) x =
      μ₁ (x ∘ sumLeftEmbed e) * noisyOpStep op pI pC pT μ₂ (x ∘ sumRightEmbed e) := by
  rw [noisyOpStep_apply, noisyOpStep_apply, depolarizeStep_apply, depolarizeStep_apply,
    opPerm_inv, opPerm_inv, mapNoisyOp_support, mapNoisyOp_errorProb, Finset.card_map,
    suppSub_map_right, Finset.sum_image (fun a _ b _ h ↦ sumCombine_right_inj e 0 h)]
  have hx := sumCombine_self e x
  have hperm : (mapNoisyOp (sumRightEmbed e) op).perm x =
      sumCombine e (x ∘ sumLeftEmbed e) (op.perm (x ∘ sumRightEmbed e)) := by
    conv_lhs => rw [← hx]
    exact mapNoisyOp_perm_right e op _ _
  rw [hperm, sumCombine_comp_left, sumCombine_comp_right]
  have hsum : ∑ v ∈ suppSub op.support,
        μ₁ ((x + sumCombine e 0 v) ∘ sumLeftEmbed e) *
          μ₂ ((x + sumCombine e 0 v) ∘ sumRightEmbed e) =
      μ₁ (x ∘ sumLeftEmbed e) * ∑ v ∈ suppSub op.support, μ₂ (x ∘ sumRightEmbed e + v) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    conv_lhs =>
      rw [← hx, ← sumCombine_add_right, sumCombine_comp_left, sumCombine_comp_right]
  rw [hsum]; ring

/-- Executing disjoint noisy operations on the two factors of `e : α₁ ⊕ α₂ ≃ β` preserves product
distributions factorwise. -/
theorem evalNoisyOps_prod_split {α₁ α₂ β : Type*} [Fintype α₁] [Fintype α₂] [Fintype β]
    [DecidableEq α₁] [DecidableEq α₂] [DecidableEq β] (e : α₁ ⊕ α₂ ≃ β)
    (ops₁ : List (NoisyOp α₁)) (ops₂ : List (NoisyOp α₂)) (pI pC pT : ℝ)
    (μ₁ : (α₁ → ZMod 2) → ℝ) (μ₂ : (α₂ → ZMod 2) → ℝ) (x : β → ZMod 2) :
    evalNoisyOps (mapNoisyOps (sumLeftEmbed e) ops₁ ++ mapNoisyOps (sumRightEmbed e) ops₂)
        pI pC pT (fun y ↦ μ₁ (y ∘ sumLeftEmbed e) * μ₂ (y ∘ sumRightEmbed e)) x =
      evalNoisyOps ops₁ pI pC pT μ₁ (x ∘ sumLeftEmbed e) *
        evalNoisyOps ops₂ pI pC pT μ₂ (x ∘ sumRightEmbed e) := by
  have hL : ∀ (l₁ : List (NoisyOp α₁)) (ν₁ : (α₁ → ZMod 2) → ℝ) (ν₂ : (α₂ → ZMod 2) → ℝ),
      evalNoisyOps (mapNoisyOps (sumLeftEmbed e) l₁) pI pC pT
        (fun y ↦ ν₁ (y ∘ sumLeftEmbed e) * ν₂ (y ∘ sumRightEmbed e)) =
        fun y ↦ evalNoisyOps l₁ pI pC pT ν₁ (y ∘ sumLeftEmbed e) *
          ν₂ (y ∘ sumRightEmbed e) := by
    intro l₁; induction l₁ with
    | nil => intro ν₁ ν₂; simp [evalNoisyOps_nil]
    | cons op l₁ ih =>
      intro ν₁ ν₂
      simp only [mapNoisyOps_cons, evalNoisyOps_cons]
      have hfn : noisyOpStep (mapNoisyOp (sumLeftEmbed e) op) pI pC pT
          (fun y ↦ ν₁ (y ∘ sumLeftEmbed e) * ν₂ (y ∘ sumRightEmbed e)) =
          fun y ↦ noisyOpStep op pI pC pT ν₁ (y ∘ sumLeftEmbed e) *
            ν₂ (y ∘ sumRightEmbed e) := funext fun y ↦ noisyOpStep_prod_left e op pI pC pT ν₁ ν₂ y
      rw [hfn, ih]
  have hR : ∀ (l₂ : List (NoisyOp α₂)) (ν₁ : (α₁ → ZMod 2) → ℝ) (ν₂ : (α₂ → ZMod 2) → ℝ),
      evalNoisyOps (mapNoisyOps (sumRightEmbed e) l₂) pI pC pT
        (fun y ↦ ν₁ (y ∘ sumLeftEmbed e) * ν₂ (y ∘ sumRightEmbed e)) =
        fun y ↦ ν₁ (y ∘ sumLeftEmbed e) *
          evalNoisyOps l₂ pI pC pT ν₂ (y ∘ sumRightEmbed e) := by
    intro l₂; induction l₂ with
    | nil => intro ν₁ ν₂; simp [evalNoisyOps_nil]
    | cons op l₂ ih =>
      intro ν₁ ν₂
      simp only [mapNoisyOps_cons, evalNoisyOps_cons]
      have hfn : noisyOpStep (mapNoisyOp (sumRightEmbed e) op) pI pC pT
          (fun y ↦ ν₁ (y ∘ sumLeftEmbed e) * ν₂ (y ∘ sumRightEmbed e)) =
          fun y ↦ ν₁ (y ∘ sumLeftEmbed e) *
            noisyOpStep op pI pC pT ν₂ (y ∘ sumRightEmbed e) :=
        funext fun y ↦ noisyOpStep_prod_right e op pI pC pT ν₁ ν₂ y
      rw [hfn, ih]
  rw [evalNoisyOps_append, hL, hR]

theorem indepDist_prod_split {α₁ α₂ β : Type*} [Fintype α₁] [Fintype α₂] [Fintype β]
    (e : α₁ ⊕ α₂ ≃ β) (ps : β → ℝ) (x : β → ZMod 2) :
    indepDist ps x =
      indepDist (ps ∘ sumLeftEmbed e) (x ∘ sumLeftEmbed e) *
        indepDist (ps ∘ sumRightEmbed e) (x ∘ sumRightEmbed e) := by
  simp only [indepDist_apply]
  rw [← Fintype.prod_equiv e (fun s ↦ if x (e s) = 0 then 1 - ps (e s) else ps (e s))
    (fun b ↦ if x b = 0 then 1 - ps b else ps b) (fun _ ↦ rfl)]
  rw [Fintype.prod_sum_type]
  rfl

/-- Marginal distribution on `α₁ → ZMod 2` obtained by summing `μ` over the `α₂` factor along
`e : α₁ ⊕ α₂ ≃ β`. -/
noncomputable def marginal₁ {α₁ α₂ β : Type*} [Fintype α₂] [DecidableEq α₂]
    (e : α₁ ⊕ α₂ ≃ β) (μ : (β → ZMod 2) → ℝ) (u : α₁ → ZMod 2) : ℝ :=
  ∑ w : α₂ → ZMod 2, μ (sumCombine e u w)

theorem marginal₁_apply {α₁ α₂ β : Type*} [Fintype α₂] [DecidableEq α₂]
    (e : α₁ ⊕ α₂ ≃ β) (μ : (β → ZMod 2) → ℝ) (u : α₁ → ZMod 2) :
    marginal₁ e μ u = ∑ w : α₂ → ZMod 2, μ (sumCombine e u w) := by rfl

theorem noisyOpStep_sumCombine_left {α₁ α₂ β : Type*} [Fintype α₁] [Fintype α₂] [Fintype β]
    [DecidableEq α₁] [DecidableEq α₂] [DecidableEq β] (e : α₁ ⊕ α₂ ≃ β) (op : NoisyOp α₁)
    (pI pC pT : ℝ) (μ : (β → ZMod 2) → ℝ) :
    marginal₁ e (noisyOpStep (mapNoisyOp (sumLeftEmbed e) op) pI pC pT μ) =
      noisyOpStep op pI pC pT (marginal₁ e μ) := by
  ext u
  dsimp [marginal₁]
  simp_rw [noisyOpStep_apply, depolarizeStep_apply, opPerm_inv, mapNoisyOp_support,
    mapNoisyOp_errorProb, Finset.card_map, suppSub_map_left,
    Finset.sum_image (fun a _ b _ h ↦ sumCombine_left_inj e 0 h),
    Finset.sum_add_distrib, ← Finset.mul_sum, mapNoisyOp_perm_left]
  congr 1
  rw [Finset.sum_comm]
  refine congrArg _ (Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_)
  rw [← sumCombine_add_left]

theorem noisyOpStep_sumCombine_right {α₁ α₂ β : Type*} [Fintype α₂] [Fintype β]
    [DecidableEq α₂] [DecidableEq β] (e : α₁ ⊕ α₂ ≃ β) (op : NoisyOp α₂)
    (pI pC pT : ℝ) (μ : (β → ZMod 2) → ℝ) :
    marginal₁ e (noisyOpStep (mapNoisyOp (sumRightEmbed e) op) pI pC pT μ) = marginal₁ e μ := by
  ext u
  dsimp [marginal₁]
  have hstep : ∑ w : α₂ → ZMod 2,
      noisyOpStep (mapNoisyOp (sumRightEmbed e) op) pI pC pT μ (sumCombine e u w) =
      ∑ w : α₂ → ZMod 2, noisyOpStep op pI pC pT (fun w' ↦ μ (sumCombine e u w')) w :=
    Finset.sum_congr rfl fun w _ ↦ by
      simp_rw [noisyOpStep_apply, depolarizeStep_apply, opPerm_inv, mapNoisyOp_support,
        mapNoisyOp_errorProb, Finset.card_map, suppSub_map_right,
        Finset.sum_image (fun a _ b _ h ↦ sumCombine_right_inj e 0 h), mapNoisyOp_perm_right]
      congr 2
      exact Finset.sum_congr rfl fun v _ ↦ by rw [← sumCombine_add_right]
  rw [hstep]
  simp_rw [noisyOpStep_def]
  exact sum_depolarizeStep op.support (op.errorProb pI pC pT) (fun w' ↦ μ (sumCombine e u w'))
    op.perm

theorem sum_eq_marginal₁ {α₁ α₂ β : Type*} [Fintype α₁] [Fintype α₂] [Fintype β]
    [DecidableEq α₁] [DecidableEq α₂] [DecidableEq β] (e : α₁ ⊕ α₂ ≃ β) (K₁ : Finset α₁)
    (μ : (β → ZMod 2) → ℝ) :
    (∑ x : β → ZMod 2, μ x * (outputErrorWeight (K₁.map (sumLeftEmbed e)) x : ℝ)) =
      ∑ u : α₁ → ZMod 2, marginal₁ e μ u * (outputErrorWeight K₁ u : ℝ) := by
  let equiv : (α₁ → ZMod 2) × (α₂ → ZMod 2) ≃ (β → ZMod 2) :=
    { toFun := fun p ↦ sumCombine e p.1 p.2
      invFun := fun x ↦ (x ∘ sumLeftEmbed e, x ∘ sumRightEmbed e)
      left_inv := fun p ↦
        Prod.ext (sumCombine_comp_left e p.1 p.2) (sumCombine_comp_right e p.1 p.2)
      right_inv := fun x ↦ sumCombine_self e x }
  rw [← Fintype.sum_equiv equiv (fun p ↦
    μ (sumCombine e p.1 p.2) * (outputErrorWeight K₁ p.1 : ℝ)) _ (fun p ↦ by
    congr 1; simp only [equiv, Equiv.coe_fn_mk, outputErrorWeight_def]
    congr 1; refine Finset.card_bij (fun k _ ↦ sumLeftEmbed e k) (fun k hk ↦ ?_)
      (fun _ _ _ _ h ↦ (sumLeftEmbed e).injective h) (fun b hb ↦ ?_)
    · rw [Finset.mem_filter] at hk ⊢
      refine ⟨Finset.mem_map.mpr ⟨k, hk.1, rfl⟩, ?_⟩
      have hc : sumCombine e p.1 p.2 (sumLeftEmbed e k) = p.1 k :=
        congrFun (sumCombine_comp_left e p.1 p.2) k
      rw [hc]; exact hk.2
    · rw [Finset.mem_filter, Finset.mem_map] at hb
      obtain ⟨⟨k, hk, rfl⟩, hne⟩ := hb
      have hc : sumCombine e p.1 p.2 (sumLeftEmbed e k) = p.1 k :=
        congrFun (sumCombine_comp_left e p.1 p.2) k
      exact ⟨k, Finset.mem_filter.mpr ⟨hk, by rw [← hc]; exact hne⟩, rfl⟩)]
  rw [Fintype.sum_prod_type]
  simp_rw [marginal₁, Finset.sum_mul]

/-- At `pI = 0`, idle operations in `evalNoisyOps` can be stripped without changing the output
distribution. -/
theorem evalNoisyOps_zero_idle {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ops : List (NoisyOp ι)) (pC pT : ℝ) (μ : (ι → ZMod 2) → ℝ) :
    evalNoisyOps ops 0 pC pT μ =
      evalNoisyOps (ops.filter fun op ↦ !op.isIdle) 0 pC pT μ := by
  induction ops generalizing μ with
  | nil => rfl
  | cons op ops ih =>
    simp only [List.filter_cons, evalNoisyOps_cons]
    cases op with
    | idle q =>
      have hid : noisyOpStep (.idle q) 0 pC pT μ = μ := by
        ext x; rw [noisyOpStep_apply, depolarizeStep_apply, NoisyOp.errorProb_idle,
          NoisyOp.perm_idle]
        simp [Equiv.Perm.one_def]
      simp only [NoisyOp.isIdle_idle, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hid, ih]
    | gate g =>
      simp only [NoisyOp.isIdle_gate, Bool.not_false, ↓reduceIte, evalNoisyOps_cons, ih]

/-- At `pI = 0`, evaluating `S.toNoisyOps` agrees with evaluating `S.toCircuit.map NoisyOp.gate`. -/
theorem evalNoisyOps_toNoisyOps_zero_idle {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : ParallelSchedule ι) (pC pT : ℝ) (μ : (ι → ZMod 2) → ℝ) :
    evalNoisyOps S.toNoisyOps 0 pC pT μ =
      evalNoisyOps (S.toCircuit.map NoisyOp.gate) 0 pC pT μ := by
  rw [evalNoisyOps_zero_idle, ParallelSchedule.toNoisyOps_def, ParallelSchedule.toCircuit_def]
  congr 1
  rw [List.filter_flatten]
  have hr : ∀ r : List (Gate ι),
      (roundToNoisyOps r).filter (fun op ↦ !op.isIdle) = r.map NoisyOp.gate := fun r ↦ by
    rw [roundToNoisyOps_def, List.filter_append]
    have h1 : (r.map NoisyOp.gate).filter (fun op ↦ !op.isIdle) = r.map NoisyOp.gate :=
      List.filter_eq_self.mpr fun op hop ↦ by
        obtain ⟨g, _, rfl⟩ := List.mem_map.mp hop; simp [NoisyOp.isIdle_gate]
    have h2 : ((Finset.univ.filter fun q ↦ q ∉ r.foldr (fun g s ↦ g.support ∪ s) ∅).toList.map
        NoisyOp.idle).filter (fun op ↦ !op.isIdle) = [] :=
      List.filter_eq_nil_iff.mpr fun op hop ↦ by
        obtain ⟨q, _, rfl⟩ := List.mem_map.mp hop; simp [NoisyOp.isIdle_idle]
    rw [h1, h2, List.append_nil]
  induction S.rounds with
  | nil => rfl
  | cons r rs ih => simp only [List.map_cons, List.flatten_cons, hr, ih, List.map_append]

end Papers.arxiv_2209_05391
