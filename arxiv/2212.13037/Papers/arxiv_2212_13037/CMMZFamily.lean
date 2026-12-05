module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Tang, Yue Zhou, "Equivalence and
   automorphism groups of two families of maximum scattered linear sets", arXiv:2212.13037,
   https://arxiv.org/abs/2212.13037, DOI: https://doi.org/10.1360/SSM-2022-0073. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2212_13037.CMMZPrelims

/-!
# Section 3: The Csajbók–Marino–Montanucci–Zullo Family (`le:U_equivalence_0`–`th:LP_equivalence`)

Formalization of the Csajbók–Marino–Montanucci–Zullo (CMMZ) family
$f_\theta(x) = x^q + x^{q^3} + \theta x^{q^5}$ ($\theta^2 + \theta = 1$) over $\mathbb{F}_{q^6}$
with $q$ odd, its inverse map $h_\alpha$, $\Gamma\mathrm{L}$-equivalence lemmas
(`le:U_equivalence_0`, `le:U_equivalence_1`), and $\mathrm{P\Gamma L}$-equivalence of all family
members (`th:LP_equivalence`) from Section 3 (`main.tex` lines 238--389) of Wei Tang and Yue Zhou,
*Equivalence and automorphism groups of two families of maximum scattered linear sets*
(`arXiv:2212.13037`).

## Main declarations

* `Papers.arxiv_2212_13037.cmmzMap` and `Papers.arxiv_2212_13037.cmmzInvMap`:
  $f_\theta(x) = x^q + x^{q^3} + \theta x^{q^5}$ and its inverse
  $h_\theta(x) = -(\theta^q + 1) x^q + x^{q^3} + x^{q^5}$.
* `Papers.arxiv_2212_13037.cmmz_galGammaEquiv_of_mod_five_two_three` (`le:U_equivalence_0`):
  $\mathrm{GL}(2, q^6) \rtimes \mathrm{Gal}(\mathbb{F}_{q^6}/\mathbb{F}_q)$-equivalence (and
  $\Gamma\mathrm{L}$-equivalence) when $q \equiv \pm 2 \pmod 5$.
* `Papers.arxiv_2212_13037.cmmz_eq_of_galGammaEquiv_of_mod_five` and
  `Papers.arxiv_2212_13037.cmmz_eq_of_gammaEquiv_of_char_mod_five` (`le:U_equivalence_1`):
  relative rigidity for $q \equiv 0, \pm 1 \pmod 5$ and full $\Gamma\mathrm{L}$-rigidity for
  $p \equiv 0, \pm 1 \pmod 5$.
* `Papers.arxiv_2212_13037.cmmz_galPglEquiv` and `Papers.arxiv_2212_13037.cmmz_pglEquiv`
  (`th:LP_equivalence`): all CMMZ linear sets are $\mathrm{PGL} \rtimes \mathrm{Gal}$-equivalent and
  $\mathrm{P\Gamma L}$-equivalent for every odd prime power $q$.
* `Papers.arxiv_2212_13037.cmmzDiagAutSet`, `Papers.arxiv_2212_13037.cmmzAntiDiagAutSet`,
  `Papers.arxiv_2212_13037.cmmzRelDiagAutSet`, and
  `Papers.arxiv_2212_13037.cmmzRelAntiDiagAutSet`: full and relative diagonal and
  anti-diagonal stabilizer subsets $\mathcal{D}, \mathcal{C}$ for `th:Aut`.

## Formalization Notes

* `le:U_equivalence_1` (`main.tex` lines 289--295): the statement asserts $\theta = \delta$ under
  $\Gamma\mathrm{L}(2, q^6)$-equivalence for all odd $q \equiv 0, \pm 1 \pmod 5$, whereas the proof
  considers only $\mathbb{F}_q$-fixing field automorphisms (`galGammaEquiv`). For non-prime $q$
  with prime characteristic $p \equiv \pm 2 \pmod 5$ and $q = p^{2k} \equiv -1 \pmod 5$ (such as
  $q = 9$), the $p$-th power Frobenius makes $U_{f_\theta}$ and $U_{f_\delta}$
  $\Gamma\mathrm{L}(2, q^6)$-equivalent even when $\theta \neq \delta$. Formalized faithfully via
  `cmmz_eq_of_galGammaEquiv_of_mod_five` (for `Nat.card F % 5 ∈ {0, 1, 4}`) and
  `cmmz_eq_of_gammaEquiv_of_char_mod_five` (for `ringChar F % 5 ∈ {0, 1, 4}`).

## Source correspondence

* `main.tex` lines 238--244, 273--389: CMMZ family definitions, `le:U_equivalence_0`,
  `le:U_equivalence_1`, and `th:LP_equivalence`.
-/

public section

namespace Papers.arxiv_2212_13037

open scoped BigOperators

/-! ### 1. CMMZ Maps and Their Explicit Inverse Maps -/

section CMMZMaps

variable {F E : Type*} [Field F] [Field E] [Algebra F E] [Finite E]

private lemma sum_fin_six {α : Type*} [AddCommMonoid α] {n : ℕ} (hn : n = 6) (f : Fin n → α) :
    ∑ i : Fin n, f i =
      f ⟨0, by omega⟩ + (f ⟨1, by omega⟩ + (f ⟨2, by omega⟩ +
        (f ⟨3, by omega⟩ + (f ⟨4, by omega⟩ + f ⟨5, by omega⟩)))) := by
  subst hn
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_one]
  rfl

variable (F) in
/-- The Csajbók–Marino–Montanucci–Zullo $q$-polynomial map
$f_\theta(x) = x^q + x^{q^3} + \theta x^{q^5}$ over $E / F$ with $\dim_F E = 6$. -/
@[expose]
noncomputable def cmmzMap (hn : Module.finrank F E = 6) (θ : E) : E →ₗ[F] E :=
  qPolyEval F (fun i ↦
    let j := Fin.cast hn i
    if j.1 = 1 then 1 else if j.1 = 3 then 1 else if j.1 = 5 then θ else 0)

/-- Definitional unfolding of `cmmzMap`. -/
theorem cmmzMap_def (hn : Module.finrank F E = 6) (θ : E) :
    cmmzMap F hn θ = qPolyEval F (fun i ↦
      let j := Fin.cast hn i
      if j.1 = 1 then 1 else if j.1 = 3 then 1 else if j.1 = 5 then θ else 0) := rfl

/-- Evaluation formula for `cmmzMap`:
`cmmzMap F hn θ x = x ^ q + x ^ (q ^ 3) + θ * x ^ (q ^ 5)`. -/
@[simp]
theorem cmmzMap_apply (hn : Module.finrank F E = 6) (θ x : E) :
    cmmzMap F hn θ x =
      x ^ Nat.card F + x ^ (Nat.card F ^ 3) + θ * x ^ (Nat.card F ^ 5) := by
  rw [cmmzMap_def, qPolyEval_apply, sum_fin_six hn]
  simp [pow_one, add_assoc]

/-- Coefficient vector of `cmmzMap`. -/
@[simp]
theorem qCoeffs_cmmzMap (hn : Module.finrank F E = 6) (θ : E) :
    qCoeffs F (cmmzMap F hn θ) =
      fun i ↦ if i.1 = 1 then 1 else if i.1 = 3 then 1 else if i.1 = 5 then θ else 0 := by
  rw [cmmzMap_def, qCoeffs_qPolyEval]
  rfl

/-- Conjugating `cmmzMap F hn θ` by `τ : RingAut E` yields `cmmzMap F hn (τ θ)`. -/
@[simp]
theorem conjRingAut_cmmzMap (hn : Module.finrank F E = 6) (θ : E) (τ : RingAut E) :
    conjRingAut F τ (cmmzMap F hn θ) = cmmzMap F hn (τ θ) := by
  rw [cmmzMap_def, cmmzMap_def, conjRingAut_qPolyEval]
  congr 1
  ext i
  dsimp only
  split_ifs <;> simp

variable (F) in
/-- Inverse $q$-polynomial map $h_\alpha(x) = -(\alpha^q + 1) x^q + x^{q^3} + x^{q^5}$ to
`cmmzMap F hn α` whenever $\alpha^2 + \alpha = 1$ and $\alpha^{q^2} = \alpha$. -/
@[expose]
noncomputable def cmmzInvMap (hn : Module.finrank F E = 6) (α : E) : E →ₗ[F] E :=
  qPolyEval F (fun i ↦
    let j := Fin.cast hn i
    if j.1 = 1 then -(α ^ Nat.card F + 1) else if j.1 = 3 then 1 else if j.1 = 5 then 1 else 0)

/-- Definitional unfolding of `cmmzInvMap`. -/
theorem cmmzInvMap_def (hn : Module.finrank F E = 6) (α : E) :
    cmmzInvMap F hn α = qPolyEval F (fun i ↦
      let j := Fin.cast hn i
      if j.1 = 1 then -(α ^ Nat.card F + 1) else if j.1 = 3 then 1 else if j.1 = 5 then 1 else 0) :=
  rfl

/-- Evaluation formula for `cmmzInvMap`. -/
@[simp]
theorem cmmzInvMap_apply (hn : Module.finrank F E = 6) (α x : E) :
    cmmzInvMap F hn α x =
      -(α ^ Nat.card F + 1) * x ^ Nat.card F + x ^ (Nat.card F ^ 3) + x ^ (Nat.card F ^ 5) := by
  rw [cmmzInvMap_def, qPolyEval_apply, sum_fin_six hn]
  simp [pow_one, add_assoc]

/-- Coefficient vector of `cmmzInvMap`. -/
@[simp]
theorem qCoeffs_cmmzInvMap (hn : Module.finrank F E = 6) (α : E) :
    qCoeffs F (cmmzInvMap F hn α) =
      fun i ↦ if i.1 = 1 then -(α ^ Nat.card F + 1) else
        if i.1 = 3 then 1 else if i.1 = 5 then 1 else 0 := by
  rw [cmmzInvMap_def, qCoeffs_qPolyEval]
  rfl

end CMMZMaps

/-! ### 2. Composition and Adjoint Identities for `cmmzMap` and `cmmzInvMap` -/

section InverseIdentities

variable {F E : Type*} [Field F] [Field E] [Algebra F E] [Finite E]

/-- Composition identity `cmmzInvMap F hn α (cmmzMap F hn α x) = x` whenever `Odd (Nat.card F)`
and `α ^ 2 + α = 1`. -/
theorem cmmzInvMap_comp_cmmzMap (hn : Module.finrank F E = 6) (hodd : Odd (Nat.card F))
    {α : E} (hα : α ^ 2 + α = 1) (x : E) :
    cmmzInvMap F hn α (cmmzMap F hn α x) = x := by
  have _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  set q := Nat.card F
  have hα_q2 : α ^ (q ^ 2) = α :=
    IntermediateField.mem_frobeniusPow.mp (mem_frobeniusPow_two_of_sq_add_eq_one hodd hα)
  have hα_q3 : α ^ (q ^ 3) = α ^ q := by rw [pow_succ, pow_mul, hα_q2]
  have hα_q5 : α ^ (q ^ 5) = α ^ q := by
    rw [show (5 : ℕ) = 2 + 3 by norm_num, pow_add, pow_mul, hα_q2, hα_q3]
  have hα_q_sq : (α ^ q) ^ 2 + α ^ q = 1 := by
    rw [← pow_mul, mul_comm q 2, pow_mul, ← Projectivization.qFrob_apply F E (α ^ 2),
      ← Projectivization.qFrob_apply F E α, ← map_add, hα, map_one]
  have hqpow_add : ∀ (t : ℕ) (u v : E), (u + v) ^ (q ^ t) = u ^ (q ^ t) + v ^ (q ^ t) :=
    fun t u v ↦ by
      rw [← Projectivization.qFrob_pow_apply F E t, map_add,
        Projectivization.qFrob_pow_apply, Projectivization.qFrob_pow_apply]
  have hq_add : ∀ u v : E, (u + v) ^ q = u ^ q + v ^ q := fun u v ↦ by
    simpa only [pow_one] using hqpow_add 1 u v
  have hqpow_frob : ∀ (z : E) (i j : ℕ), (z ^ (q ^ i)) ^ (q ^ j) = z ^ (q ^ ((i + j) % 6)) := by
    intro z i j
    rw [← pow_mul, ← pow_add, ← hn]
    exact pow_natCard_pow_mod (F := F) (i + j) z
  have hqpow_frob1_l : ∀ (z : E) (j : ℕ), (z ^ q) ^ (q ^ j) = z ^ (q ^ ((1 + j) % 6)) := by
    intro z j
    rw [← pow_mul, ← pow_succ', ← hn, Nat.add_comm j 1]
    exact pow_natCard_pow_mod (F := F) (1 + j) z
  have hqpow_frob1_r : ∀ (z : E) (i : ℕ), (z ^ (q ^ i)) ^ q = z ^ (q ^ ((i + 1) % 6)) := by
    intro z i
    rw [← pow_mul, ← pow_succ, ← hn]
    exact pow_natCard_pow_mod (F := F) (i + 1) z
  have hqpow_frob1_1 : ∀ (z : E), (z ^ q) ^ q = z ^ (q ^ 2) := fun z ↦ by
    rw [← pow_mul, ← sq]
  rw [cmmzInvMap_apply, cmmzMap_apply]
  have t1 : (x ^ q + x ^ (q ^ 3) + α * x ^ (q ^ 5)) ^ q =
      x ^ (q ^ 2) + x ^ (q ^ 4) + α ^ q * x := by
    simp only [hq_add, mul_pow, hqpow_frob1_1, hqpow_frob1_r x 3, hqpow_frob1_r x 5]
    norm_num
  have t2 : (x ^ q + x ^ (q ^ 3) + α * x ^ (q ^ 5)) ^ (q ^ 3) =
      x ^ (q ^ 4) + x + α ^ q * x ^ (q ^ 2) := by
    simp only [hqpow_add 3, mul_pow, hqpow_frob1_l x 3, hqpow_frob x 3 3, hqpow_frob x 5 3,
      hα_q3]
    norm_num
  have t3 : (x ^ q + x ^ (q ^ 3) + α * x ^ (q ^ 5)) ^ (q ^ 5) =
      x + x ^ (q ^ 2) + α ^ q * x ^ (q ^ 4) := by
    simp only [hqpow_add 5, mul_pow, hqpow_frob1_l x 5, hqpow_frob x 3 5, hqpow_frob x 5 5,
      hα_q5]
    norm_num
  rw [t1, t2, t3]
  linear_combination -x * hα_q_sq

/-- Reverse composition `cmmzMap F hn α (cmmzInvMap F hn α x) = x`. -/
theorem cmmzMap_comp_cmmzInvMap (hn : Module.finrank F E = 6) (hodd : Odd (Nat.card F))
    {α : E} (hα : α ^ 2 + α = 1) (x : E) :
    cmmzMap F hn α (cmmzInvMap F hn α x) = x := by
  have hbij : Function.Bijective (cmmzMap F hn α) :=
    (Finite.injective_iff_bijective).mp fun u v huv ↦ by
      have := congrArg (cmmzInvMap F hn α) huv
      rwa [cmmzInvMap_comp_cmmzMap hn hodd hα, cmmzInvMap_comp_cmmzMap hn hodd hα] at this
  obtain ⟨y, rfl⟩ := hbij.2 x
  rw [cmmzInvMap_comp_cmmzMap hn hodd hα]

/-- `cmmzMap F hn α x ≠ 0` whenever `x ≠ 0`, `Odd (Nat.card F)`, and `α ^ 2 + α = 1`. -/
theorem cmmzMap_ne_zero_of_ne_zero (hn : Module.finrank F E = 6) (hodd : Odd (Nat.card F))
    {α : E} (hα : α ^ 2 + α = 1) {x : E} (hx : x ≠ 0) :
    cmmzMap F hn α x ≠ 0 := by
  intro hz
  apply hx
  have h0 := congrArg (cmmzInvMap F hn α) hz
  rw [cmmzInvMap_comp_cmmzMap hn hodd hα, map_zero] at h0
  exact h0

/-- Adjoint of `cmmzInvMap F hn α` is `cmmzMap F hn (-1 - α)` whenever `Module.finrank F E = 6`.
-/
theorem qAdjointCoeffs_cmmzInvMap (hn : Module.finrank F E = 6) (α : E) :
    qAdjointCoeffs F (qCoeffs F (cmmzInvMap F hn α)) = qCoeffs F (cmmzMap F hn (-1 - α)) := by
  have _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  have _ : NeZero (Module.finrank F E) := ⟨Module.finrank_pos.ne'⟩
  have hq0 : Nat.card F ≠ 0 := Finite.card_pos.ne'
  have hneg : (-(α ^ Nat.card F + 1)) ^ (Nat.card F ^ 5) = -1 - α := by
    have hsub : -(α ^ Nat.card F + 1) = (-1 - α) ^ Nat.card F := by
      rw [← Projectivization.qFrob_apply F E (-1 - α), map_sub, map_neg, map_one,
        Projectivization.qFrob_apply]
      ring
    rw [hsub, ← pow_mul, ← pow_succ']
    simpa [hn] using pow_natCard_pow_mod (F := F) 6 (-1 - α)
  ext i
  rw [qAdjointCoeffs_apply, qCoeffs_cmmzInvMap, qCoeffs_cmmzMap]
  have hi_lt : i.1 < 6 := hn ▸ i.2
  have hneg_val : (-i).1 = (6 - i.1) % 6 := by
    rw [Fin.val_neg']
    simp only [hn]
  interval_cases hval : i.1
  · have hnv : (-i).1 = 0 := by rw [hneg_val]
    simp [hval, hnv]
  · have hnv : (-i).1 = 5 := by rw [hneg_val]
    simp [hval, hnv]
  · have hnv : (-i).1 = 4 := by rw [hneg_val]
    simp [hval, hnv, hq0]
  · have hnv : (-i).1 = 3 := by rw [hneg_val]
    simp [hval, hnv]
  · have hnv : (-i).1 = 2 := by rw [hneg_val]
    simp [hval, hnv, hq0]
  · have hnv : (-i).1 = 1 := by rw [hneg_val]
    dsimp only
    simp only [hval, hnv, ite_false, ite_true, show (5 : ℕ) ≠ 1 by omega,
      show (5 : ℕ) ≠ 3 by omega]
    exact hneg

end InverseIdentities

/-! ### 3. Subspace Equivalence (`le:U_equivalence_0` and `le:U_equivalence_1`) -/

section SubspaceEquivalence

variable {F E : Type*} [Field F] [Field E] [Algebra F E] [Finite E]

/-- `le:U_equivalence_0` (`main.tex` line 275): when `q` is odd and `q % 5 ∈ {2, 3}`, any two
CMMZ subspaces `graphSubmodule F (cmmzMap F hn θ)` and `graphSubmodule F (cmmzMap F hn δ)` are
`galGammaEquiv F`-equivalent (hence `gammaEquiv F`-equivalent). -/
theorem cmmz_galGammaEquiv_of_mod_five_two_three (hn : Module.finrank F E = 6)
    (hodd : Odd (Nat.card F)) (hmod : Nat.card F % 5 = 2 ∨ Nat.card F % 5 = 3)
    {θ δ : E} (hθ : θ ^ 2 + θ = 1) (hδ : δ ^ 2 + δ = 1) :
    galGammaEquiv F (graphSubmodule F (cmmzMap F hn θ))
      (graphSubmodule F (cmmzMap F hn δ)) := by
  rcases eq_or_eq_neg_sub_one_of_sq_add_eq_one hθ hδ with rfl | h_opp
  · refine ⟨1, fun _ ↦ rfl, ?_⟩
    ext v
    simp [one_smul]
  · have hθq : θ ^ Nat.card F = -1 - θ :=
      pow_natCard_eq_neg_sub_one_of_mod_five_two_three hodd hmod hθ
    have hδ_eq : (Projectivization.qFrob F E) θ = δ := by
      rw [Projectivization.qFrob_apply, hθq]
      linear_combination -h_opp
    refine ⟨⟨1, (Projectivization.qFrob F E).toRingEquiv⟩, fun c ↦ AlgEquiv.commutes _ c, ?_⟩
    rw [gammaLinearMapSubmoduleF_graphSubmodule_eq_iff, conjRingAut_cmmzMap]
    intro y
    change 0 * y + 1 * cmmzMap F hn ((Projectivization.qFrob F E) θ) y =
      cmmzMap F hn δ (1 * y + 0 * cmmzMap F hn ((Projectivization.qFrob F E) θ) y)
    rw [hδ_eq]
    simp

/-- `ΓL`-equivalence corollary of `le:U_equivalence_0`. -/
theorem cmmz_gammaEquiv_of_mod_five_two_three (hn : Module.finrank F E = 6)
    (hodd : Odd (Nat.card F)) (hmod : Nat.card F % 5 = 2 ∨ Nat.card F % 5 = 3)
    {θ δ : E} (hθ : θ ^ 2 + θ = 1) (hδ : δ ^ 2 + δ = 1) :
    gammaEquiv F (graphSubmodule F (cmmzMap F hn θ))
      (graphSubmodule F (cmmzMap F hn δ)) := by
  obtain ⟨g, _, hg⟩ := cmmz_galGammaEquiv_of_mod_five_two_three hn hodd hmod hθ hδ
  exact ⟨g, hg⟩

private lemma cmmz_ringAut_eq_of_gammaLinearMapSubmoduleF_eq (hn : Module.finrank F E = 6)
    (hodd : Odd (Nat.card F))
    (hmod : Nat.card F % 5 = 0 ∨ Nat.card F % 5 = 1 ∨ Nat.card F % 5 = 4)
    {θ δ : E} (hθ : θ ^ 2 + θ = 1) (hδ : δ ^ 2 + δ = 1)
    {M : GL (Fin 2) E} {τ : RingAut E}
    (hγ : gammaLinearMapSubmoduleF F ⟨M, τ⟩ (graphSubmodule F (cmmzMap F hn θ)) =
      graphSubmodule F (cmmzMap F hn δ)) :
    τ θ = δ := by
  have _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  set q := Nat.card F
  set θ' := τ θ
  have hθ' : θ' ^ 2 + θ' = 1 := by
    calc θ' ^ 2 + θ' = τ (θ ^ 2 + θ) := by simp [θ']
      _ = 1 := by rw [hθ, map_one]
  have hθ'q : θ' ^ q = θ' := by
    have h := mem_bot_of_sq_add_eq_one (F := F) hodd hmod hθ'
    rwa [← IntermediateField.frobeniusPow_one (K := F) (L := E),
      IntermediateField.mem_frobeniusPow, pow_one] at h
  have hδq : δ ^ q = δ := by
    have h := mem_bot_of_sq_add_eq_one (F := F) hodd hmod hδ
    rwa [← IntermediateField.frobeniusPow_one (K := F) (L := E),
      IntermediateField.mem_frobeniusPow, pow_one] at h
  have hθ'_q3 : θ' ^ (q ^ 3) = θ' := by
    rw [show (3 : ℕ) = 1 + 2 by norm_num, pow_add, pow_one, pow_mul, hθ'q, sq, pow_mul,
      hθ'q, hθ'q]
  have hθ'_q5 : θ' ^ (q ^ 5) = θ' := by
    rw [show (5 : ℕ) = 3 + 2 by norm_num, pow_add, pow_mul, hθ'_q3, sq, pow_mul, hθ'q, hθ'q]
  have hδ_q2 : δ ^ (q ^ 2) = δ := by rw [sq, pow_mul, hδq, hδq]
  have hfn := (gammaLinearMapSubmoduleF_graphSubmodule_eq_iff M τ _ _).mp hγ
  rw [conjRingAut_cmmzMap] at hfn
  set a := M.val 0 0
  set b := M.val 0 1
  set c := M.val 1 0
  set d := M.val 1 1
  let cL : Fin (Module.finrank F E) → E := fun i ↦
    if i.1 = 0 then c else if i.1 = 1 then d else if i.1 = 3 then d else
      if i.1 = 5 then d * θ' else 0
  let cR : Fin (Module.finrank F E) → E := fun i ↦
    if i.1 = 0 then b ^ q * θ' + b ^ (q ^ 3) + b ^ (q ^ 5) * δ
    else if i.1 = 1 then a ^ q
    else if i.1 = 2 then b ^ q + b ^ (q ^ 3) * θ' + b ^ (q ^ 5) * δ
    else if i.1 = 3 then a ^ (q ^ 3)
    else if i.1 = 4 then b ^ q + b ^ (q ^ 3) + b ^ (q ^ 5) * θ' * δ
    else if i.1 = 5 then a ^ (q ^ 5) * δ else 0
  have hc_eq : cL = cR := by
    apply qPolyEval_injective F
    ext y
    have hqpow_add : ∀ (t : ℕ) (u v : E), (u + v) ^ (q ^ t) = u ^ (q ^ t) + v ^ (q ^ t) :=
      fun t u v ↦ by
        rw [← Projectivization.qFrob_pow_apply F E t, map_add,
          Projectivization.qFrob_pow_apply, Projectivization.qFrob_pow_apply]
    have hq_add : ∀ u v : E, (u + v) ^ q = u ^ q + v ^ q := fun u v ↦ by
      simpa only [pow_one] using hqpow_add 1 u v
    have hy_frob : ∀ i j : ℕ, (y ^ (q ^ i)) ^ (q ^ j) = y ^ (q ^ ((i + j) % 6)) := by
      intro i j
      rw [← pow_mul, ← pow_add, ← hn]
      exact pow_natCard_pow_mod (F := F) (i + j) y
    have hy_frob1_l : ∀ j : ℕ, (y ^ q) ^ (q ^ j) = y ^ (q ^ ((1 + j) % 6)) := by
      intro j
      rw [← pow_mul, ← pow_succ', ← hn, Nat.add_comm j 1]
      exact pow_natCard_pow_mod (F := F) (1 + j) y
    have hy_frob1_r : ∀ i : ℕ, (y ^ (q ^ i)) ^ q = y ^ (q ^ ((i + 1) % 6)) := by
      intro i
      rw [← pow_mul, ← pow_succ, ← hn]
      exact pow_natCard_pow_mod (F := F) (i + 1) y
    have hy_frob1_1 : (y ^ q) ^ q = y ^ (q ^ 2) := by rw [← pow_mul, ← sq]
    have hy := hfn y
    simp only [cmmzMap_apply] at hy
    have hL : qPolyEval F cL y = c * y + d * (y ^ q + y ^ (q ^ 3) + θ' * y ^ (q ^ 5)) := by
      rw [qPolyEval_apply, sum_fin_six hn]
      simp [cL]
      ring
    have hR : qPolyEval F cR y =
        (a * y + b * (y ^ q + y ^ (q ^ 3) + θ' * y ^ (q ^ 5))) ^ q +
        (a * y + b * (y ^ q + y ^ (q ^ 3) + θ' * y ^ (q ^ 5))) ^ (q ^ 3) +
        δ * (a * y + b * (y ^ q + y ^ (q ^ 3) + θ' * y ^ (q ^ 5))) ^ (q ^ 5) := by
      rw [qPolyEval_apply, sum_fin_six hn]
      simp only [cR, pow_zero, pow_one]
      norm_num
      simp only [hq_add, hqpow_add 3, hqpow_add 5, mul_pow, hy_frob1_1, hy_frob1_r 3,
        hy_frob1_r 5, hy_frob1_l 3, hy_frob 3 3, hy_frob 5 3, hy_frob1_l 5, hy_frob 3 5,
        hy_frob 5 5, hθ'q, hθ'_q3, hθ'_q5]
      norm_num
      ring
    rw [hL, hR]
    exact hy
  have h1 := congrFun hc_eq ⟨1, by omega⟩
  have h2 := congrFun hc_eq ⟨2, by omega⟩
  have h3 := congrFun hc_eq ⟨3, by omega⟩
  have h4 := congrFun hc_eq ⟨4, by omega⟩
  have h5 := congrFun hc_eq ⟨5, by omega⟩
  dsimp only [cL, cR] at h1 h2 h3 h4 h5
  norm_num at h1 h2 h3 h4 h5
  by_cases hb : b = 0
  · have hdet : a * d - b * c ≠ 0 := gl2_det_ne_zero M
    rw [hb, zero_mul, sub_zero] at hdet
    have hd0 : d ≠ 0 := right_ne_zero_of_mul hdet
    have ha3 : a ^ (q ^ 3) = a ^ q := by rw [← h3, h1]
    have ha5 : a ^ (q ^ 5) = d := by
      calc a ^ (q ^ 5) = (a ^ (q ^ 3)) ^ (q ^ 2) := by
            rw [show (5 : ℕ) = 3 + 2 by norm_num, pow_add, pow_mul]
        _ = (a ^ q) ^ (q ^ 2) := by rw [ha3]
        _ = a ^ (q ^ 3) := by rw [← pow_mul, ← pow_succ']
        _ = d := h3.symm
    rw [ha5] at h5
    exact mul_left_cancel₀ hd0 h5
  · exfalso
    have hfac : (b ^ (q ^ 3) - b ^ (q ^ 5) * δ) * (1 - θ') = 0 := by
      linear_combination h4.symm - h2.symm
    have hbd : b ^ (q ^ 3) = b ^ (q ^ 5) * δ :=
      sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right
        (sub_ne_zero.mpr (ne_one_of_sq_add_eq_one hθ').symm))
    have hb7 : b ^ (q ^ 7) = b ^ q := by simpa [hn] using pow_natCard_pow_mod (F := F) 7 b
    have hbd5 : b ^ (q ^ 5) = b ^ q * δ := by
      have hp := congrArg (· ^ (q ^ 2)) hbd
      rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, hδ_q2,
        show 3 + 2 = 5 by norm_num, show 5 + 2 = 7 by norm_num, hb7] at hp
      exact hp
    have hbd1 : b ^ q = b ^ (q ^ 3) * δ := by
      have hp := congrArg (· ^ (q ^ 2)) hbd5
      rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_succ', ← pow_add, hδ_q2,
        show 5 + 2 = 7 by norm_num, hb7] at hp
      exact hp
    have hδ3 : b ^ (q ^ 3) = b ^ (q ^ 3) * δ ^ 3 := by
      calc b ^ (q ^ 3) = b ^ (q ^ 5) * δ := hbd
        _ = (b ^ q * δ) * δ := by rw [hbd5]
        _ = (b ^ (q ^ 3) * δ) * δ * δ := by rw [hbd1]
        _ = b ^ (q ^ 3) * δ ^ 3 := by ring
    have hδ3_1 : δ ^ 3 = 1 :=
      (mul_left_cancel₀ (pow_ne_zero (q ^ 3) hb) (by simpa using hδ3)).symm
    have h2E : (2 : E) ≠ 0 := fun h2 ↦
      odd_natCard_iff_two_ne_zero.mp hodd ((algebraMap F E).injective (by rw [map_ofNat, map_zero,
        h2]))
    have hδ_eq_1 : δ = 1 := by
      apply mul_left_cancel₀ h2E
      linear_combination hδ3_1 - (δ - 1) * hδ
    exact ne_one_of_sq_add_eq_one hδ hδ_eq_1

/-- `le:U_equivalence_1` (`main.tex` line 289, relative group): for odd `q` with
`q % 5 ∈ {0, 1, 4}`, if `graphSubmodule F (cmmzMap F hn θ)` and
`graphSubmodule F (cmmzMap F hn δ)` are `galGammaEquiv F`-equivalent, then `θ = δ`. -/
theorem cmmz_eq_of_galGammaEquiv_of_mod_five (hn : Module.finrank F E = 6)
    (hodd : Odd (Nat.card F))
    (hmod : Nat.card F % 5 = 0 ∨ Nat.card F % 5 = 1 ∨ Nat.card F % 5 = 4)
    {θ δ : E} (hθ : θ ^ 2 + θ = 1) (hδ : δ ^ 2 + δ = 1)
    (hgal : galGammaEquiv F (graphSubmodule F (cmmzMap F hn θ))
      (graphSubmodule F (cmmzMap F hn δ))) :
    θ = δ := by
  obtain ⟨⟨M, τ⟩, hfix, hγ⟩ := hgal
  have hτ : τ θ = δ :=
    cmmz_ringAut_eq_of_gammaLinearMapSubmoduleF_eq hn hodd hmod hθ hδ hγ
  obtain ⟨θ₀, rfl⟩ := IntermediateField.mem_bot.mp (mem_bot_of_sq_add_eq_one (F := F) hodd hmod hθ)
  rwa [hfix θ₀] at hτ

/-- `le:U_equivalence_1` (full `ΓL` version): when `ringChar F % 5 ∈ {0, 1, 4}` and `q` is odd,
`gammaEquiv F (graphSubmodule F (cmmzMap F hn θ)) (graphSubmodule F (cmmzMap F hn δ))` implies
`θ = δ`. -/
theorem cmmz_eq_of_gammaEquiv_of_char_mod_five (hn : Module.finrank F E = 6)
    (hodd : Odd (Nat.card F))
    (hchar : ringChar F % 5 = 0 ∨ ringChar F % 5 = 1 ∨ ringChar F % 5 = 4)
    {θ δ : E} (hθ : θ ^ 2 + θ = 1) (hδ : δ ^ 2 + δ = 1)
    (hγ : gammaEquiv F (graphSubmodule F (cmmzMap F hn θ))
      (graphSubmodule F (cmmzMap F hn δ))) :
    θ = δ := by
  have _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  have hmod := natCard_mod_five_of_ringChar_mod_five (F := F) hchar
  obtain ⟨⟨M, τ⟩, hγ_eq⟩ := hγ
  have hτ := cmmz_ringAut_eq_of_gammaLinearMapSubmoduleF_eq hn hodd hmod hθ hδ hγ_eq
  rwa [ringAut_eq_self_of_char_mod_five hodd hchar hθ τ] at hτ

end SubspaceEquivalence

/-! ### 4. $\mathrm{P\Gamma L}$-Equivalence of All CMMZ Family Members (`th:LP_equivalence`) -/

section ProjectiveEquivalence

variable {F E : Type*} [Field F] [Field E] [Algebra F E] [Finite E]

/-- `th:LP_equivalence` (`main.tex` line 371, relative group): for every odd prime power $q$ and any
$\theta, \delta \in E$ with $\theta^2 + \theta = 1$ and $\delta^2 + \delta = 1$,
`qLinearSet E (cmmzMap F hn θ)` and `qLinearSet E (cmmzMap F hn δ)` are `galPglEquiv F`-equivalent.
-/
theorem cmmz_galPglEquiv (hn : Module.finrank F E = 6) (hodd : Odd (Nat.card F))
    {θ δ : E} (hθ : θ ^ 2 + θ = 1) (hδ : δ ^ 2 + δ = 1) :
    galPglEquiv F (qLinearSet E (cmmzMap F hn θ)) (qLinearSet E (cmmzMap F hn δ)) := by
  by_cases hmod23 : Nat.card F % 5 = 2 ∨ Nat.card F % 5 = 3
  · exact galPglEquiv_of_galGammaEquiv
      (cmmz_galGammaEquiv_of_mod_five_two_three hn hodd hmod23 hθ hδ)
  · rcases eq_or_eq_neg_sub_one_of_sq_add_eq_one hθ hδ with rfl | h_opp
    · refine ⟨1, fun _ ↦ rfl, by simp⟩
    · let M : GL (Fin 2) E := gl2Of 0 1 1 0 (by norm_num)
      refine ⟨⟨M, 1⟩, fun _ ↦ rfl, ?_⟩
      let f := cmmzMap F hn θ
      let h := cmmzInvMap F hn θ
      have hact : pglAct (Matrix.mkProjectiveGammaLinear 2 E ⟨M, 1⟩) '' qLinearSet E f =
          qLinearSet E h := by
        rw [pglAct_qLinearSet_eq_iff]
        have hconj : conjRingAut F (1 : RingAut E) f = f := by
          ext x; rfl
        refine ⟨fun y hy0 ↦ ?_, ?_⟩
        · simp only [M, gl2Of_val_zero_zero, gl2Of_val_zero_one, zero_mul, one_mul, zero_add,
            hconj]
          exact cmmzMap_ne_zero_of_ne_zero hn hodd hθ hy0
        · ext z
          simp only [Set.mem_ofPred_eq, M, gl2Of_val_zero_zero, gl2Of_val_zero_one,
            gl2Of_val_one_zero, gl2Of_val_one_one, one_mul, zero_mul, add_zero, zero_add,
            hconj, mem_slopeSet_iff]
          constructor
          · rintro ⟨y, hy0, rfl⟩
            refine ⟨f y, cmmzMap_ne_zero_of_ne_zero hn hodd hθ hy0, ?_⟩
            rw [cmmzInvMap_comp_cmmzMap hn hodd hθ]
          · rintro ⟨w, hw0, rfl⟩
            refine ⟨h w, fun hz ↦ hw0 ?_, ?_⟩
            · have := congrArg f hz
              rwa [cmmzMap_comp_cmmzInvMap hn hodd hθ, map_zero] at this
            · rw [cmmzMap_comp_cmmzInvMap hn hodd hθ]
      have h_adj : qLinearSet E h = qLinearSet E (cmmzMap F hn δ) := by
        have hδ_eq : -1 - θ = δ := by linear_combination -h_opp
        have hq : qLinearSet E h =
            qLinearSet E (qPolyEval F (qAdjointCoeffs F (qCoeffs F h))) := by
          have := qLinearSet_qPolyEval_adjoint (F := F) (E := E) (qCoeffs F h)
          rw [qPolyEval_qCoeffs] at this
          exact this.symm
        rw [hq, qAdjointCoeffs_cmmzInvMap hn θ, qPolyEval_qCoeffs, hδ_eq]
      exact hact.trans h_adj

/-- `th:LP_equivalence` (`main.tex` line 371): for every odd prime power $q$, all elements of the
CMMZ family are $\mathrm{P\Gamma L}(2, q^6)$-equivalent. -/
theorem cmmz_pglEquiv (hn : Module.finrank F E = 6) (hodd : Odd (Nat.card F))
    {θ δ : E} (hθ : θ ^ 2 + θ = 1) (hδ : δ ^ 2 + δ = 1) :
    pglEquiv (qLinearSet E (cmmzMap F hn θ)) (qLinearSet E (cmmzMap F hn δ)) := by
  obtain ⟨g, _, hg⟩ := cmmz_galPglEquiv hn hodd hθ hδ
  exact ⟨Matrix.mkProjectiveGammaLinear 2 E g, hg⟩

end ProjectiveEquivalence

/-! ### 5. Diagonal and Anti-Diagonal Automorphism Sets $\mathcal{D}$ and $\mathcal{C}$ -/

section AutSetDefs

variable (F : Type*) {E : Type*} [Field E]

/-- Diagonal automorphism subset $\mathcal{D}$ of $\mathrm{P\Gamma L}(2, E)$ for the CMMZ map
at parameter `θ`. -/
@[expose]
def cmmzDiagAutSet (θ : E) : Set (Matrix.ProjectiveGammaLinearGroup 2 E) :=
  {g | ∃ (d : E) (τ : RingAut E) (hd : d ^ (Nat.card F + 1) = 1),
    τ θ = θ ∧
      g = Matrix.mkProjectiveGammaLinear 2 E
        ⟨gl2Of 1 0 0 d (by
          rw [one_mul, zero_mul, sub_zero]
          intro h0
          rw [h0, zero_pow (Nat.succ_ne_zero _)] at hd
          exact zero_ne_one hd), τ⟩}

/-- Membership characterization for `cmmzDiagAutSet`. -/
@[simp]
theorem mem_cmmzDiagAutSet_iff (θ : E) (g : Matrix.ProjectiveGammaLinearGroup 2 E) :
    g ∈ cmmzDiagAutSet F θ ↔
      ∃ (d : E) (τ : RingAut E) (hd : d ^ (Nat.card F + 1) = 1),
        τ θ = θ ∧
          g = Matrix.mkProjectiveGammaLinear 2 E
            ⟨gl2Of 1 0 0 d (by
              rw [one_mul, zero_mul, sub_zero]
              intro h0
              rw [h0, zero_pow (Nat.succ_ne_zero _)] at hd
              exact zero_ne_one hd), τ⟩ := Iff.rfl

/-- Anti-diagonal automorphism subset $\mathcal{C}$ of $\mathrm{P\Gamma L}(2, E)$ for the CMMZ
map at parameter `θ`. -/
@[expose]
def cmmzAntiDiagAutSet (θ : E) : Set (Matrix.ProjectiveGammaLinearGroup 2 E) :=
  {g | ∃ (c : E) (τ : RingAut E) (hc : c ^ (Nat.card F + 1) = 1),
    τ θ * θ = -1 ∧
      g = Matrix.mkProjectiveGammaLinear 2 E
        ⟨gl2Of 0 1 c 0 (by
          rw [zero_mul, one_mul, zero_sub, neg_ne_zero]
          intro h0
          rw [h0, zero_pow (Nat.succ_ne_zero _)] at hc
          exact zero_ne_one hc), τ⟩}

/-- Membership characterization for `cmmzAntiDiagAutSet`. -/
@[simp]
theorem mem_cmmzAntiDiagAutSet_iff (θ : E) (g : Matrix.ProjectiveGammaLinearGroup 2 E) :
    g ∈ cmmzAntiDiagAutSet F θ ↔
      ∃ (c : E) (τ : RingAut E) (hc : c ^ (Nat.card F + 1) = 1),
        τ θ * θ = -1 ∧
          g = Matrix.mkProjectiveGammaLinear 2 E
            ⟨gl2Of 0 1 c 0 (by
              rw [zero_mul, one_mul, zero_sub, neg_ne_zero]
              intro h0
              rw [h0, zero_pow (Nat.succ_ne_zero _)] at hc
              exact zero_ne_one hc), τ⟩ := Iff.rfl

section RelAutSetDefs

variable [Field F] [Algebra F E]

/-- Relative diagonal automorphism subset $\mathcal{D}_{\mathrm{rel}}$ inside
$\mathrm{PGL}(2, E) \rtimes \mathrm{Gal}(E / F)$. -/
@[expose]
def cmmzRelDiagAutSet (θ : E) : Set (Matrix.ProjectiveGammaLinearGroup 2 E) :=
  {g | ∃ (d : E) (τ : E ≃ₐ[F] E) (hd : d ^ (Nat.card F + 1) = 1),
    τ θ = θ ∧
      g = Matrix.mkProjectiveGammaLinear 2 E
        ⟨gl2Of 1 0 0 d (by
          rw [one_mul, zero_mul, sub_zero]
          intro h0
          rw [h0, zero_pow (Nat.succ_ne_zero _)] at hd
          exact zero_ne_one hd), τ.toRingEquiv⟩}

/-- Membership characterization for `cmmzRelDiagAutSet`. -/
@[simp]
theorem mem_cmmzRelDiagAutSet_iff (θ : E) (g : Matrix.ProjectiveGammaLinearGroup 2 E) :
    g ∈ cmmzRelDiagAutSet F θ ↔
      ∃ (d : E) (τ : E ≃ₐ[F] E) (hd : d ^ (Nat.card F + 1) = 1),
        τ θ = θ ∧
          g = Matrix.mkProjectiveGammaLinear 2 E
            ⟨gl2Of 1 0 0 d (by
              rw [one_mul, zero_mul, sub_zero]
              intro h0
              rw [h0, zero_pow (Nat.succ_ne_zero _)] at hd
              exact zero_ne_one hd), τ.toRingEquiv⟩ := Iff.rfl

/-- Relative anti-diagonal automorphism subset $\mathcal{C}_{\mathrm{rel}}$ inside
$\mathrm{PGL}(2, E) \rtimes \mathrm{Gal}(E / F)$. -/
@[expose]
def cmmzRelAntiDiagAutSet (θ : E) : Set (Matrix.ProjectiveGammaLinearGroup 2 E) :=
  {g | ∃ (c : E) (τ : E ≃ₐ[F] E) (hc : c ^ (Nat.card F + 1) = 1),
    τ θ * θ = -1 ∧
      g = Matrix.mkProjectiveGammaLinear 2 E
        ⟨gl2Of 0 1 c 0 (by
          rw [zero_mul, one_mul, zero_sub, neg_ne_zero]
          intro h0
          rw [h0, zero_pow (Nat.succ_ne_zero _)] at hc
          exact zero_ne_one hc), τ.toRingEquiv⟩}

/-- Membership characterization for `cmmzRelAntiDiagAutSet`. -/
@[simp]
theorem mem_cmmzRelAntiDiagAutSet_iff (θ : E) (g : Matrix.ProjectiveGammaLinearGroup 2 E) :
    g ∈ cmmzRelAntiDiagAutSet F θ ↔
      ∃ (c : E) (τ : E ≃ₐ[F] E) (hc : c ^ (Nat.card F + 1) = 1),
        τ θ * θ = -1 ∧
          g = Matrix.mkProjectiveGammaLinear 2 E
            ⟨gl2Of 0 1 c 0 (by
              rw [zero_mul, one_mul, zero_sub, neg_ne_zero]
              intro h0
              rw [h0, zero_pow (Nat.succ_ne_zero _)] at hc
              exact zero_ne_one hc), τ.toRingEquiv⟩ := Iff.rfl

/-- Decomposition of `cmmzRelDiagAutSet` as `cmmzDiagAutSet` intersected with relative
`PGL(2, E) ⋊ Gal(E / F)` elements. -/
theorem mem_cmmzRelDiagAutSet_iff_and (θ : E) (g : Matrix.ProjectiveGammaLinearGroup 2 E) :
    g ∈ cmmzRelDiagAutSet F θ ↔
      g ∈ cmmzDiagAutSet F θ ∧
        ∃ M : GL (Fin 2) E, ∃ τ : E ≃ₐ[F] E,
          g = Matrix.mkProjectiveGammaLinear 2 E ⟨M, τ.toRingEquiv⟩ := by
  constructor
  · rintro ⟨d, τ, hd, hτ, rfl⟩
    exact ⟨⟨d, τ.toRingEquiv, hd, hτ, rfl⟩, ⟨_, τ, rfl⟩⟩
  · rintro ⟨⟨d, τ, hd, hτ, rfl⟩, ⟨M, τ₀, hM⟩⟩
    obtain ⟨rfl, _⟩ := (mkProjectiveGammaLinear_eq_iff _ _ _ _).mp hM
    exact ⟨d, τ₀, hd, hτ, rfl⟩

/-- Decomposition of `cmmzRelAntiDiagAutSet` as `cmmzAntiDiagAutSet` intersected with relative
`PGL(2, E) ⋊ Gal(E / F)` elements. -/
theorem mem_cmmzRelAntiDiagAutSet_iff_and (θ : E) (g : Matrix.ProjectiveGammaLinearGroup 2 E) :
    g ∈ cmmzRelAntiDiagAutSet F θ ↔
      g ∈ cmmzAntiDiagAutSet F θ ∧
        ∃ M : GL (Fin 2) E, ∃ τ : E ≃ₐ[F] E,
          g = Matrix.mkProjectiveGammaLinear 2 E ⟨M, τ.toRingEquiv⟩ := by
  constructor
  · rintro ⟨c, τ, hc, hτ, rfl⟩
    exact ⟨⟨c, τ.toRingEquiv, hc, hτ, rfl⟩, ⟨_, τ, rfl⟩⟩
  · rintro ⟨⟨c, τ, hc, hτ, rfl⟩, ⟨M, τ₀, hM⟩⟩
    obtain ⟨rfl, _⟩ := (mkProjectiveGammaLinear_eq_iff _ _ _ _).mp hM
    exact ⟨c, τ₀, hc, hτ, rfl⟩

end RelAutSetDefs

end AutSetDefs

end Papers.arxiv_2212_13037
