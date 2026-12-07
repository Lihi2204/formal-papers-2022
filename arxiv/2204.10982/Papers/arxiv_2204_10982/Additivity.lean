module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Rauh, Pradeep Kr. Banerjee,
   Eckehard Olbrich, Guido Montúfar, and Jürgen Jost, "Continuity and Additivity Properties
   of Information Decompositions", arXiv:2204.10982 (v2), https://arxiv.org/abs/2204.10982.
   Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_10982.BrojaAndDep
public import Papers.arxiv_2204_10982.MeasuresBasic

/-!
# Additivity Definitions and Additivity of $I_{\BROJA}$, $\min$, and the UI Construction

Formalizes product distributions, the additivity and superadditivity predicates, additivity of
$I_{\BROJA}$ (BROJA13 Lemma 19), superadditivity and
crossing non-additivity of minima, and the repaired additivity
analysis of the UI construction from Section 4 of `arXiv:2204.10982v2`.

## Source correspondence
- `CAD-PID.tex`.

## Formalization Notes
- `not_isTripleAdditive_uiConstr_of_crossing` repairs  by
  supplying the omitted crossing hypothesis `I(S; Y) - δ_Y < I(S; Z) - δ_Z` at one distribution
  and `I(S; Z) - δ_Z < I(S; Y) - δ_Y` at another.
-/

public section
noncomputable section
open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter Set InformationTheory

namespace Papers.arxiv_2204_10982
universe u v

section ProductDistributions
section
variable {α β γ δ : Type*}

/-- Independent product distribution `p ⊗ q` on `α × β`. -/
def pmfProd (p : PMF α) (q : PMF β) : PMF (α × β) := p.prod q
lemma pmfProd_def (p : PMF α) (q : PMF β) : pmfProd p q = p.prod q := by rfl
@[simp, grind =] lemma prob_prod (p : PMF α) (q : PMF β) (a : α) (b : β) :
    prob (p.prod q) (a, b) = prob p a * prob q b := by
  rw [prob_def, prob_def, prob_def, PMF.prod_apply, ENNReal.toReal_mul]
lemma prob_prod_apply (p : PMF α) (q : PMF β) (x : α × β) :
    prob (p.prod q) x = prob p x.1 * prob q x.2 := prob_prod p q x.1 x.2
@[simp, grind =] lemma prob_pmfProd (p : PMF α) (q : PMF β) (a : α) (b : β) :
    prob (pmfProd p q) (a, b) = prob p a * prob q b := by rw [pmfProd_def, prob_prod]

lemma prod_map_prod (p : PMF α) (q : PMF β) (f : α → γ) (g : β → δ) :
    (p.prod q).map (Prod.map f g) = (p.map f).prod (q.map g) := by
  classical
  refine PMF.ext fun ⟨c, d⟩ ↦ ?_
  rw [PMF.map_apply, PMF.prod_apply, PMF.map_apply, PMF.map_apply, _root_.tsum_prod']
  simp only [Prod.map_apply, Prod.mk.injEq, PMF.prod_apply]
  have hite (a : α) (b : β) : (if c = f a ∧ d = g b then p a * q b else 0) =
      (if c = f a then p a else 0) * (if d = g b then q b else 0) := by split_ifs <;> simp_all
  simp_rw [hite, ENNReal.tsum_mul_left]; rw [ENNReal.tsum_mul_right]

lemma prod_swap (p : PMF α) (q : PMF β) : (p.prod q).map Prod.swap = q.prod p := by
  classical
  refine PMF.ext fun ⟨b, a⟩ ↦ ?_
  rw [PMF.map_apply, tsum_eq_single (a, b) fun ⟨a', b'⟩ hx ↦ by
    simp only [Prod.swap_prod_mk, Prod.mk.injEq]; rw [ite_eq_right]
    rintro ⟨rfl, rfl⟩; exact hx rfl]
  simp [PMF.prod_apply, mul_comm]

@[simp] lemma prod_map_fst (p : PMF α) (q : PMF β) : (p.prod q).map Prod.fst = p := by
  classical
  refine PMF.ext fun a ↦ ?_
  rw [PMF.map_apply, _root_.tsum_prod']; simp only [PMF.prod_apply]
  rw [tsum_eq_single a]; · simp [ENNReal.tsum_mul_left]
  intro a' ha'; simp [ha'.symm]

@[simp] lemma prod_map_snd (p : PMF α) (q : PMF β) : (p.prod q).map Prod.snd = q := by
  rw [show (p.prod q).map Prod.snd = ((p.prod q).map Prod.swap).map Prod.fst by
    rw [PMF.map_comp]; rfl, prod_swap, prod_map_fst]

lemma IsFullSupport.prod {p : PMF α} {q : PMF β} (hp : IsFullSupport p) (hq : IsFullSupport q) :
    IsFullSupport (p.prod q) := fun ⟨a, b⟩ ↦ by rw [prob_prod]; exact mul_pos (hp a) (hq b)
lemma IsFullSupport.pmfProd {p : PMF α} {q : PMF β}
    (hp : IsFullSupport p) (hq : IsFullSupport q) :
    IsFullSupport (Papers.arxiv_2204_10982.pmfProd p q) := by rw [pmfProd_def]; exact hp.prod hq

/-- Independent product of two bivariate joint distributions `PMF (α × γ)` and `PMF (β × δ)`. -/
def pairProd (p : PMF (α × γ)) (q : PMF (β × δ)) : PMF ((α × β) × (γ × δ)) :=
  (p.prod q).map fun x ↦ ((x.1.1, x.2.1), (x.1.2, x.2.2))
lemma pairProd_def (p : PMF (α × γ)) (q : PMF (β × δ)) :
    pairProd p q = (p.prod q).map fun x ↦ ((x.1.1, x.2.1), (x.1.2, x.2.2)) := by rfl
@[simp, grind =] lemma prob_pairProd (p : PMF (α × γ)) (q : PMF (β × δ))
    (a : α) (b : β) (c : γ) (d : δ) :
    prob (pairProd p q) ((a, b), (c, d)) = prob p (a, c) * prob q (b, d) := by
  classical
  rw [pairProd_def, prob_def, PMF.map_apply, tsum_eq_single ((a, c), (b, d)) fun x hx ↦ by
    simp only [Prod.mk.injEq]; rw [ite_eq_right]; rintro ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩; exact hx rfl]
  simp only [ite_true, PMF.prod_apply, ENNReal.toReal_mul, prob_def]
@[simp] lemma pairProd_map_fst (p : PMF (α × γ)) (q : PMF (β × δ)) :
    (pairProd p q).map Prod.fst = (p.map Prod.fst).prod (q.map Prod.fst) := by
  rw [pairProd_def, PMF.map_comp, ← prod_map_prod]; rfl
@[simp] lemma pairProd_map_snd (p : PMF (α × γ)) (q : PMF (β × δ)) :
    (pairProd p q).map Prod.snd = (p.map Prod.snd).prod (q.map Prod.snd) := by
  rw [pairProd_def, PMF.map_comp, ← prod_map_prod]; rfl
lemma IsFullSupport.pairProd {p : PMF (α × γ)} {q : PMF (β × δ)}
    (hp : IsFullSupport p) (hq : IsFullSupport q) :
    IsFullSupport (Papers.arxiv_2204_10982.pairProd p q) := fun ⟨⟨a, b⟩, ⟨c, d⟩⟩ ↦ by
  rw [prob_pairProd]; exact mul_pos (hp (a, c)) (hq (b, d))
end

section BasicFunctionalProd
variable {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]

private lemma entropy_map_equiv (p : PMF α) (e : α ≃ β) : entropy (p.map e) = entropy p := by
  rw [entropy_def, entropy_def]
  exact (Fintype.sum_bijective e e.bijective _ _ fun a ↦ by
    rw [prob_map_injective p e.injective a]).symm

/-- Shannon entropy is additive on independent products: `H(p ⊗ q) = H(p) + H(q)`. -/
@[simp] theorem entropy_prod (p : PMF α) (q : PMF β) :
    entropy (p.prod q) = entropy p + entropy q := by
  rw [entropy_def, entropy_def, entropy_def, Fintype.sum_prod_type]
  have hterm (a : α) (b : β) : Real.negMulLog (prob (p.prod q) (a, b)) =
      prob q b * Real.negMulLog (prob p a) + prob p a * Real.negMulLog (prob q b) := by
    rw [prob_prod]
    rcases (prob_nonneg p a).eq_or_lt with ha0 | ha; · simp [← ha0]
    rcases (prob_nonneg q b).eq_or_lt with hb0 | hb; · simp [← hb0]
    simp only [Real.negMulLog, Real.log_mul ha.ne' hb.ne']; ring
  simp_rw [hterm, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun a b ↦ prob q b * Real.negMulLog (prob p a))]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sum_prob_eq_one, one_mul]

/-- Conditional entropy on a product equals the entropy of the first marginal. -/
@[simp] theorem condEntropy_prod (p : PMF α) (q : PMF β) :
    condEntropy (p.prod q) = entropy p := by
  rw [condEntropy_eq_joint_sub, entropy_prod, prod_map_snd]; ring

/-- Mutual information vanishes on an independent product distribution. -/
@[simp] theorem mutualInfo_prod (p : PMF α) (q : PMF β) : mutualInfo (p.prod q) = 0 := by
  rw [mutualInfo_def, prod_map_fst, prod_map_snd, entropy_prod]; ring

/-- KL divergence tensorizes on independent products under absolute continuity. -/
theorem klDivReal_prod (p₁ q₁ : PMF α) (p₂ q₂ : PMF β)
    (hac₁ : ∀ a, prob q₁ a = 0 → prob p₁ a = 0) (hac₂ : ∀ b, prob q₂ b = 0 → prob p₂ b = 0) :
    klDivReal (p₁.prod p₂) (q₁.prod q₂) = klDivReal p₁ q₁ + klDivReal p₂ q₂ := by
  rw [klDivReal_def, klDivReal_def, klDivReal_def, Fintype.sum_prod_type]
  have hterm (a : α) (b : β) :
      prob (p₁.prod p₂) (a, b) * Real.log (prob (p₁.prod p₂) (a, b) / prob (q₁.prod q₂) (a, b)) =
        prob p₂ b * (prob p₁ a * Real.log (prob p₁ a / prob q₁ a)) +
          prob p₁ a * (prob p₂ b * Real.log (prob p₂ b / prob q₂ b)) := by
    rw [prob_prod, prob_prod]
    by_cases ha : prob p₁ a = 0; · simp [ha]
    by_cases hb : prob p₂ b = 0; · simp [hb]
    rw [mul_div_mul_comm, Real.log_mul (div_ne_zero ha fun h ↦ ha (hac₁ a h))
      (div_ne_zero hb fun h ↦ hb (hac₂ b h))]; ring
  simp_rw [hterm, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun a b ↦ prob p₂ b * (prob p₁ a * Real.log (prob p₁ a / prob q₁ a)))]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sum_prob_eq_one, one_mul]

@[simp] theorem entropy_pairProd (p : PMF (α × γ)) (q : PMF (β × δ)) :
    entropy (pairProd p q) = entropy p + entropy q := by
  let e : (α × γ) × (β × δ) ≃ (α × β) × (γ × δ) :=
    ⟨fun x ↦ ((x.1.1, x.2.1), (x.1.2, x.2.2)),
     fun y ↦ ((y.1.1, y.2.1), (y.1.2, y.2.2)), fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [pairProd_def]; exact (entropy_map_equiv (p.prod q) e).trans (entropy_prod p q)
@[simp] theorem condEntropy_pairProd (p : PMF (α × γ)) (q : PMF (β × δ)) :
    condEntropy (pairProd p q) = condEntropy p + condEntropy q := by
  rw [condEntropy_eq_joint_sub, condEntropy_eq_joint_sub, condEntropy_eq_joint_sub,
    entropy_pairProd, pairProd_map_snd, entropy_prod]; ring
@[simp] theorem mutualInfo_pairProd (p : PMF (α × γ)) (q : PMF (β × δ)) :
    mutualInfo (pairProd p q) = mutualInfo p + mutualInfo q := by
  rw [mutualInfo_def, mutualInfo_def, mutualInfo_def, pairProd_map_fst, pairProd_map_snd,
    entropy_pairProd, entropy_prod, entropy_prod]; ring
end BasicFunctionalProd

section TripleProduct
section
variable {S₁ Y₁ Z₁ S₂ Y₂ Z₂ : Type*}

/-- Independent product distribution `P₁ ⊗ P₂` on `(S₁ × S₂) × (Y₁ × Y₂) × (Z₁ × Z₂)`. -/
def tripleProd (P₁ : PMF (S₁ × Y₁ × Z₁)) (P₂ : PMF (S₂ × Y₂ × Z₂)) :
    PMF ((S₁ × S₂) × (Y₁ × Y₂) × (Z₁ × Z₂)) :=
  (P₁.prod P₂).map fun x ↦ ((x.1.1, x.2.1), (x.1.2.1, x.2.2.1), (x.1.2.2, x.2.2.2))
lemma tripleProd_def (P₁ : PMF (S₁ × Y₁ × Z₁)) (P₂ : PMF (S₂ × Y₂ × Z₂)) :
    tripleProd P₁ P₂ =
      (P₁.prod P₂).map fun x ↦ ((x.1.1, x.2.1), (x.1.2.1, x.2.2.1), (x.1.2.2, x.2.2.2)) := by rfl
@[simp, grind =] lemma prob_tripleProd (P₁ : PMF (S₁ × Y₁ × Z₁)) (P₂ : PMF (S₂ × Y₂ × Z₂))
    (s₁ : S₁) (s₂ : S₂) (y₁ : Y₁) (y₂ : Y₂) (z₁ : Z₁) (z₂ : Z₂) :
    prob (tripleProd P₁ P₂) ((s₁, s₂), (y₁, y₂), (z₁, z₂)) =
      prob P₁ (s₁, y₁, z₁) * prob P₂ (s₂, y₂, z₂) := by
  classical
  rw [tripleProd_def, prob_def, PMF.map_apply,
    tsum_eq_single ((s₁, y₁, z₁), (s₂, y₂, z₂)) fun x hx ↦ by
      simp only [Prod.mk.injEq]; rw [ite_eq_right]
      rintro ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩; exact hx rfl]
  simp only [ite_true, PMF.prod_apply, ENNReal.toReal_mul, prob_def]

@[simp] lemma margS_tripleProd (P₁ : PMF (S₁ × Y₁ × Z₁)) (P₂ : PMF (S₂ × Y₂ × Z₂)) :
    margS (tripleProd P₁ P₂) = (margS P₁).prod (margS P₂) := by
  rw [margS_def, tripleProd_def, margS_def, margS_def, ← prod_map_prod, PMF.map_comp]; rfl
@[simp] lemma margY_tripleProd (P₁ : PMF (S₁ × Y₁ × Z₁)) (P₂ : PMF (S₂ × Y₂ × Z₂)) :
    margY (tripleProd P₁ P₂) = (margY P₁).prod (margY P₂) := by
  rw [margY_def, tripleProd_def, margY_def, margY_def, ← prod_map_prod, PMF.map_comp]; rfl
@[simp] lemma margZ_tripleProd (P₁ : PMF (S₁ × Y₁ × Z₁)) (P₂ : PMF (S₂ × Y₂ × Z₂)) :
    margZ (tripleProd P₁ P₂) = (margZ P₁).prod (margZ P₂) := by
  rw [margZ_def, tripleProd_def, margZ_def, margZ_def, ← prod_map_prod, PMF.map_comp]; rfl
@[simp] lemma margSY_tripleProd (P₁ : PMF (S₁ × Y₁ × Z₁)) (P₂ : PMF (S₂ × Y₂ × Z₂)) :
    margSY (tripleProd P₁ P₂) = pairProd (margSY P₁) (margSY P₂) := by
  rw [margSY_def, tripleProd_def, pairProd_def, margSY_def, margSY_def,
    ← prod_map_prod, PMF.map_comp, PMF.map_comp]; rfl
@[simp] lemma margSZ_tripleProd (P₁ : PMF (S₁ × Y₁ × Z₁)) (P₂ : PMF (S₂ × Y₂ × Z₂)) :
    margSZ (tripleProd P₁ P₂) = pairProd (margSZ P₁) (margSZ P₂) := by
  rw [margSZ_def, tripleProd_def, pairProd_def, margSZ_def, margSZ_def,
    ← prod_map_prod, PMF.map_comp, PMF.map_comp]; rfl
@[simp] lemma margYZ_tripleProd (P₁ : PMF (S₁ × Y₁ × Z₁)) (P₂ : PMF (S₂ × Y₂ × Z₂)) :
    margYZ (tripleProd P₁ P₂) = pairProd (margYZ P₁) (margYZ P₂) := by
  rw [margYZ_def, tripleProd_def, pairProd_def, margYZ_def, margYZ_def,
    ← prod_map_prod, PMF.map_comp, PMF.map_comp]; rfl
@[simp] lemma swapYZ_tripleProd (P₁ : PMF (S₁ × Y₁ × Z₁)) (P₂ : PMF (S₂ × Y₂ × Z₂)) :
    swapYZ (tripleProd P₁ P₂) = tripleProd (swapYZ P₁) (swapYZ P₂) := by
  rw [swapYZ_def, tripleProd_def, tripleProd_def, swapYZ_def, swapYZ_def,
    ← prod_map_prod, PMF.map_comp, PMF.map_comp]; rfl
lemma IsFullSupport.tripleProd {P₁ : PMF (S₁ × Y₁ × Z₁)} {P₂ : PMF (S₂ × Y₂ × Z₂)}
    (h₁ : IsFullSupport P₁) (h₂ : IsFullSupport P₂) :
    IsFullSupport (Papers.arxiv_2204_10982.tripleProd P₁ P₂) :=
  fun ⟨⟨s₁, s₂⟩, ⟨y₁, y₂⟩, ⟨z₁, z₂⟩⟩ ↦ by
    rw [prob_tripleProd]; exact mul_pos (h₁ (s₁, y₁, z₁)) (h₂ (s₂, y₂, z₂))

/-- First triple marginal of a joint distribution on `(S₁ × S₂) × (Y₁ × Y₂) × (Z₁ × Z₂)`. -/
def tripleProjFst (Q : PMF ((S₁ × S₂) × (Y₁ × Y₂) × (Z₁ × Z₂))) : PMF (S₁ × Y₁ × Z₁) :=
  Q.map fun x ↦ (x.1.1, x.2.1.1, x.2.2.1)
lemma tripleProjFst_def (Q : PMF ((S₁ × S₂) × (Y₁ × Y₂) × (Z₁ × Z₂))) :
    tripleProjFst Q = Q.map fun x ↦ (x.1.1, x.2.1.1, x.2.2.1) := by rfl
/-- Second triple marginal of a joint distribution on `(S₁ × S₂) × (Y₁ × Y₂) × (Z₁ × Z₂)`. -/
def tripleProjSnd (Q : PMF ((S₁ × S₂) × (Y₁ × Y₂) × (Z₁ × Z₂))) : PMF (S₂ × Y₂ × Z₂) :=
  Q.map fun x ↦ (x.1.2, x.2.1.2, x.2.2.2)
lemma tripleProjSnd_def (Q : PMF ((S₁ × S₂) × (Y₁ × Y₂) × (Z₁ × Z₂))) :
    tripleProjSnd Q = Q.map fun x ↦ (x.1.2, x.2.1.2, x.2.2.2) := by rfl
@[simp] lemma swapYZ_tripleProjFst (Q : PMF ((S₁ × S₂) × (Y₁ × Y₂) × (Z₁ × Z₂))) :
    swapYZ (tripleProjFst Q) = tripleProjFst (swapYZ Q) := by
  rw [swapYZ_def, tripleProjFst_def, tripleProjFst_def, swapYZ_def, PMF.map_comp, PMF.map_comp]
  rfl
@[simp] lemma swapYZ_tripleProjSnd (Q : PMF ((S₁ × S₂) × (Y₁ × Y₂) × (Z₁ × Z₂))) :
    swapYZ (tripleProjSnd Q) = tripleProjSnd (swapYZ Q) := by
  rw [swapYZ_def, tripleProjSnd_def, tripleProjSnd_def, swapYZ_def, PMF.map_comp, PMF.map_comp]
  rfl
@[simp] lemma tripleProjFst_tripleProd (P₁ : PMF (S₁ × Y₁ × Z₁)) (P₂ : PMF (S₂ × Y₂ × Z₂)) :
    tripleProjFst (tripleProd P₁ P₂) = P₁ := by
  rw [tripleProjFst_def, tripleProd_def, PMF.map_comp]; exact prod_map_fst P₁ P₂
@[simp] lemma tripleProjSnd_tripleProd (P₁ : PMF (S₁ × Y₁ × Z₁)) (P₂ : PMF (S₂ × Y₂ × Z₂)) :
    tripleProjSnd (tripleProd P₁ P₂) = P₂ := by
  rw [tripleProjSnd_def, tripleProd_def, PMF.map_comp]; exact prod_map_snd P₁ P₂
lemma margSY_tripleProjFst (Q : PMF ((S₁ × S₂) × (Y₁ × Y₂) × (Z₁ × Z₂))) :
    margSY (tripleProjFst Q) = (margSY Q).map (Prod.map Prod.fst Prod.fst) := by
  rw [margSY_def, tripleProjFst_def, margSY_def, PMF.map_comp, PMF.map_comp]; rfl
lemma margSZ_tripleProjFst (Q : PMF ((S₁ × S₂) × (Y₁ × Y₂) × (Z₁ × Z₂))) :
    margSZ (tripleProjFst Q) = (margSZ Q).map (Prod.map Prod.fst Prod.fst) := by
  rw [margSZ_def, tripleProjFst_def, margSZ_def, PMF.map_comp, PMF.map_comp]; rfl
lemma margYZ_tripleProjFst (Q : PMF ((S₁ × S₂) × (Y₁ × Y₂) × (Z₁ × Z₂))) :
    margYZ (tripleProjFst Q) = (margYZ Q).map (Prod.map Prod.fst Prod.fst) := by
  rw [margYZ_def, tripleProjFst_def, margYZ_def, PMF.map_comp, PMF.map_comp]; rfl
lemma margSY_tripleProjSnd (Q : PMF ((S₁ × S₂) × (Y₁ × Y₂) × (Z₁ × Z₂))) :
    margSY (tripleProjSnd Q) = (margSY Q).map (Prod.map Prod.snd Prod.snd) := by
  rw [margSY_def, tripleProjSnd_def, margSY_def, PMF.map_comp, PMF.map_comp]; rfl
lemma margSZ_tripleProjSnd (Q : PMF ((S₁ × S₂) × (Y₁ × Y₂) × (Z₁ × Z₂))) :
    margSZ (tripleProjSnd Q) = (margSZ Q).map (Prod.map Prod.snd Prod.snd) := by
  rw [margSZ_def, tripleProjSnd_def, margSZ_def, PMF.map_comp, PMF.map_comp]; rfl
lemma margYZ_tripleProjSnd (Q : PMF ((S₁ × S₂) × (Y₁ × Y₂) × (Z₁ × Z₂))) :
    margYZ (tripleProjSnd Q) = (margYZ Q).map (Prod.map Prod.snd Prod.snd) := by
  rw [margYZ_def, tripleProjSnd_def, margYZ_def, PMF.map_comp, PMF.map_comp]; rfl
end

section FiniteTripleProd
@[simp, grind =] lemma prob_tripleProjFst {S₁ Y₁ Z₁ S₂ Y₂ Z₂ : Type*}
    [Finite S₁] [Finite Y₁] [Finite Z₁] [Fintype S₂] [Fintype Y₂] [Fintype Z₂]
    (Q : PMF ((S₁ × S₂) × (Y₁ × Y₂) × (Z₁ × Z₂))) (s₁ : S₁) (y₁ : Y₁) (z₁ : Z₁) :
    prob (tripleProjFst Q) (s₁, y₁, z₁) =
      ∑ s₂ : S₂, ∑ y₂ : Y₂, ∑ z₂ : Z₂, prob Q ((s₁, s₂), (y₁, y₂), (z₁, z₂)) := by
  classical
  let _ := Fintype.ofFinite S₁; let _ := Fintype.ofFinite Y₁; let _ := Fintype.ofFinite Z₁
  rw [tripleProjFst_def, prob_map, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, Prod.mk.injEq, ite_and]; simp

@[simp, grind =] lemma prob_tripleProjSnd {S₁ Y₁ Z₁ S₂ Y₂ Z₂ : Type*}
    [Fintype S₁] [Fintype Y₁] [Fintype Z₁] [Finite S₂] [Finite Y₂] [Finite Z₂]
    (Q : PMF ((S₁ × S₂) × (Y₁ × Y₂) × (Z₁ × Z₂))) (s₂ : S₂) (y₂ : Y₂) (z₂ : Z₂) :
    prob (tripleProjSnd Q) (s₂, y₂, z₂) =
      ∑ s₁ : S₁, ∑ y₁ : Y₁, ∑ z₁ : Z₁, prob Q ((s₁, s₂), (y₁, y₂), (z₁, z₂)) := by
  classical
  let _ := Fintype.ofFinite S₂; let _ := Fintype.ofFinite Y₂; let _ := Fintype.ofFinite Z₂
  rw [tripleProjSnd_def, prob_map, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, Prod.mk.injEq, ite_and]; simp

variable {S₁ Y₁ Z₁ S₂ Y₂ Z₂ : Type*}
  [Fintype S₁] [Fintype Y₁] [Fintype Z₁] [Fintype S₂] [Fintype Y₂] [Fintype Z₂]

@[simp] theorem entropy_tripleProd (P₁ : PMF (S₁ × Y₁ × Z₁)) (P₂ : PMF (S₂ × Y₂ × Z₂)) :
    entropy (tripleProd P₁ P₂) = entropy P₁ + entropy P₂ := by
  let e : (S₁ × Y₁ × Z₁) × (S₂ × Y₂ × Z₂) ≃ (S₁ × S₂) × (Y₁ × Y₂) × (Z₁ × Z₂) :=
    ⟨fun x ↦ ((x.1.1, x.2.1), (x.1.2.1, x.2.2.1), (x.1.2.2, x.2.2.2)),
     fun y ↦ ((y.1.1, y.2.1.1, y.2.2.1), (y.1.2, y.2.1.2, y.2.2.2)), fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [tripleProd_def]; exact (entropy_map_equiv (P₁.prod P₂) e).trans (entropy_prod P₁ P₂)

omit [Fintype Z₁] [Fintype Z₂] in
@[simp] theorem miSY_tripleProd (P₁ : PMF (S₁ × Y₁ × Z₁)) (P₂ : PMF (S₂ × Y₂ × Z₂)) :
    miSY (tripleProd P₁ P₂) = miSY P₁ + miSY P₂ := by
  rw [miSY_def, miSY_def, miSY_def, margSY_tripleProd, mutualInfo_pairProd]

omit [Fintype Y₁] [Fintype Y₂] in
@[simp] theorem miSZ_tripleProd (P₁ : PMF (S₁ × Y₁ × Z₁)) (P₂ : PMF (S₂ × Y₂ × Z₂)) :
    miSZ (tripleProd P₁ P₂) = miSZ P₁ + miSZ P₂ := by
  rw [miSZ_def, miSZ_def, miSZ_def, margSZ_tripleProd, mutualInfo_pairProd]

@[simp] theorem miSYZ_tripleProd (P₁ : PMF (S₁ × Y₁ × Z₁)) (P₂ : PMF (S₂ × Y₂ × Z₂)) :
    miSYZ (tripleProd P₁ P₂) = miSYZ P₁ + miSYZ P₂ := by
  rw [miSYZ_def, miSYZ_def, miSYZ_def, mutualInfo_def, mutualInfo_def, mutualInfo_def,
    show (tripleProd P₁ P₂).map Prod.fst = (P₁.map Prod.fst).prod (P₂.map Prod.fst) from
      margS_tripleProd P₁ P₂,
    show (tripleProd P₁ P₂).map Prod.snd = pairProd (P₁.map Prod.snd) (P₂.map Prod.snd) from
      margYZ_tripleProd P₁ P₂,
    entropy_prod, entropy_pairProd, entropy_tripleProd]; ring

@[simp] theorem cmiSYZ_tripleProd (P₁ : PMF (S₁ × Y₁ × Z₁)) (P₂ : PMF (S₂ × Y₂ × Z₂)) :
    cmiSYZ (tripleProd P₁ P₂) = cmiSYZ P₁ + cmiSYZ P₂ := by
  linarith [miSYZ_eq_miSZ_add_cmiSYZ (tripleProd P₁ P₂), miSYZ_eq_miSZ_add_cmiSYZ P₁,
    miSYZ_eq_miSZ_add_cmiSYZ P₂, miSYZ_tripleProd P₁ P₂, miSZ_tripleProd P₁ P₂]

@[simp] theorem cmiSZY_tripleProd (P₁ : PMF (S₁ × Y₁ × Z₁)) (P₂ : PMF (S₂ × Y₂ × Z₂)) :
    cmiSZY (tripleProd P₁ P₂) = cmiSZY P₁ + cmiSZY P₂ := by
  rw [← cmiSYZ_swapYZ, swapYZ_tripleProd, cmiSYZ_tripleProd, cmiSYZ_swapYZ, cmiSYZ_swapYZ]
end FiniteTripleProd
end TripleProduct
end ProductDistributions

section AdditivityDefinitions

/-- Independent product of two `n`-tuples of random variables. -/
def nTupleProd {n : ℕ} {X : Fin n → Type u} {Y : Fin n → Type v}
    (P : PMF (∀ i : Fin n, X i)) (Q : PMF (∀ i : Fin n, Y i)) :
    PMF (∀ i : Fin n, X i × Y i) := (P.prod Q).map fun ⟨x, y⟩ i ↦ (x i, y i)
lemma nTupleProd_def {n : ℕ} {X : Fin n → Type u} {Y : Fin n → Type v}
    (P : PMF (∀ i : Fin n, X i)) (Q : PMF (∀ i : Fin n, Y i)) :
    nTupleProd P Q = (P.prod Q).map fun ⟨x, y⟩ i ↦ (x i, y i) := by rfl
@[simp, grind =] lemma prob_nTupleProd {n : ℕ} {X : Fin n → Type u} {Y : Fin n → Type v}
    (P : PMF (∀ i : Fin n, X i)) (Q : PMF (∀ i : Fin n, Y i)) (z : ∀ i : Fin n, X i × Y i) :
    prob (nTupleProd P Q) z = prob P (fun i ↦ (z i).1) * prob Q (fun i ↦ (z i).2) := by
  classical
  rw [nTupleProd_def, prob_def, PMF.map_apply,
    tsum_eq_single (fun i ↦ (z i).1, fun i ↦ (z i).2) fun p hp ↦ by
      rw [ite_eq_right]; intro h; apply hp; ext1
      · funext i; exact (Prod.mk.inj (congr_fun h i)).1.symm
      · funext i; exact (Prod.mk.inj (congr_fun h i)).2.symm]
  simp only [ite_true, PMF.prod_apply, ENNReal.toReal_mul, prob_def]

/-- Additivity of an `n`-variable information measure on independent products. -/
def IsNInfoAdditive (n : ℕ)
    (I : ∀ {X : Fin n → Type u} [∀ i, Fintype (X i)], PMF (∀ i, X i) → ℝ) : Prop :=
  ∀ {X Y : Fin n → Type u} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    (P : PMF (∀ i, X i)) (Q : PMF (∀ i, Y i)), I (nTupleProd P Q) = I P + I Q
lemma isNInfoAdditive_iff (n : ℕ)
    (I : ∀ {X : Fin n → Type u} [∀ i, Fintype (X i)], PMF (∀ i, X i) → ℝ) :
    IsNInfoAdditive n I ↔ ∀ {X Y : Fin n → Type u} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
      (P : PMF (∀ i, X i)) (Q : PMF (∀ i, Y i)), I (nTupleProd P Q) = I P + I Q := by rfl
/-- Superadditivity of an `n`-variable information measure on independent products. -/
def IsNInfoSuperadditive (n : ℕ)
    (I : ∀ {X : Fin n → Type u} [∀ i, Fintype (X i)], PMF (∀ i, X i) → ℝ) : Prop :=
  ∀ {X Y : Fin n → Type u} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    (P : PMF (∀ i, X i)) (Q : PMF (∀ i, Y i)), I P + I Q ≤ I (nTupleProd P Q)
lemma isNInfoSuperadditive_iff (n : ℕ)
    (I : ∀ {X : Fin n → Type u} [∀ i, Fintype (X i)], PMF (∀ i, X i) → ℝ) :
    IsNInfoSuperadditive n I ↔ ∀ {X Y : Fin n → Type u} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
      (P : PMF (∀ i, X i)) (Q : PMF (∀ i, Y i)), I P + I Q ≤ I (nTupleProd P Q) := by rfl
/-- Subadditivity of an `n`-variable information measure on independent products. -/
def IsNInfoSubadditive (n : ℕ)
    (I : ∀ {X : Fin n → Type u} [∀ i, Fintype (X i)], PMF (∀ i, X i) → ℝ) : Prop :=
  ∀ {X Y : Fin n → Type u} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    (P : PMF (∀ i, X i)) (Q : PMF (∀ i, Y i)), I (nTupleProd P Q) ≤ I P + I Q
lemma isNInfoSubadditive_iff (n : ℕ)
    (I : ∀ {X : Fin n → Type u} [∀ i, Fintype (X i)], PMF (∀ i, X i) → ℝ) :
    IsNInfoSubadditive n I ↔ ∀ {X Y : Fin n → Type u} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
      (P : PMF (∀ i, X i)) (Q : PMF (∀ i, Y i)), I (nTupleProd P Q) ≤ I P + I Q := by rfl

/-- Additivity of a bivariate triple information functional under independent products. -/
def IsTripleAdditive
    (I : ∀ {S Y Z : Type u} [Fintype S] [Fintype Y] [Fintype Z], PMF (S × Y × Z) → ℝ) : Prop :=
  ∀ {S₁ Y₁ Z₁ S₂ Y₂ Z₂ : Type u} [Fintype S₁] [Fintype Y₁] [Fintype Z₁] [Fintype S₂]
    [Fintype Y₂] [Fintype Z₂] (P₁ : PMF (S₁ × Y₁ × Z₁)) (P₂ : PMF (S₂ × Y₂ × Z₂)),
    I (tripleProd P₁ P₂) = I P₁ + I P₂
lemma isTripleAdditive_iff
    (I : ∀ {S Y Z : Type u} [Fintype S] [Fintype Y] [Fintype Z], PMF (S × Y × Z) → ℝ) :
    IsTripleAdditive I ↔ ∀ {S₁ Y₁ Z₁ S₂ Y₂ Z₂ : Type u} [Fintype S₁] [Fintype Y₁] [Fintype Z₁]
      [Fintype S₂] [Fintype Y₂] [Fintype Z₂] (P₁ : PMF (S₁ × Y₁ × Z₁)) (P₂ : PMF (S₂ × Y₂ × Z₂)),
      I (tripleProd P₁ P₂) = I P₁ + I P₂ := by rfl
/-- Superadditivity of a bivariate triple information functional under independent products. -/
def IsTripleSuperadditive
    (I : ∀ {S Y Z : Type u} [Fintype S] [Fintype Y] [Fintype Z], PMF (S × Y × Z) → ℝ) : Prop :=
  ∀ {S₁ Y₁ Z₁ S₂ Y₂ Z₂ : Type u} [Fintype S₁] [Fintype Y₁] [Fintype Z₁] [Fintype S₂]
    [Fintype Y₂] [Fintype Z₂] (P₁ : PMF (S₁ × Y₁ × Z₁)) (P₂ : PMF (S₂ × Y₂ × Z₂)),
    I P₁ + I P₂ ≤ I (tripleProd P₁ P₂)
lemma isTripleSuperadditive_iff
    (I : ∀ {S Y Z : Type u} [Fintype S] [Fintype Y] [Fintype Z], PMF (S × Y × Z) → ℝ) :
    IsTripleSuperadditive I ↔ ∀ {S₁ Y₁ Z₁ S₂ Y₂ Z₂ : Type u} [Fintype S₁] [Fintype Y₁]
      [Fintype Z₁] [Fintype S₂] [Fintype Y₂] [Fintype Z₂]
      (P₁ : PMF (S₁ × Y₁ × Z₁)) (P₂ : PMF (S₂ × Y₂ × Z₂)),
      I P₁ + I P₂ ≤ I (tripleProd P₁ P₂) := by rfl
/-- Subadditivity of a bivariate triple information functional under independent products. -/
def IsTripleSubadditive
    (I : ∀ {S Y Z : Type u} [Fintype S] [Fintype Y] [Fintype Z], PMF (S × Y × Z) → ℝ) : Prop :=
  ∀ {S₁ Y₁ Z₁ S₂ Y₂ Z₂ : Type u} [Fintype S₁] [Fintype Y₁] [Fintype Z₁] [Fintype S₂]
    [Fintype Y₂] [Fintype Z₂] (P₁ : PMF (S₁ × Y₁ × Z₁)) (P₂ : PMF (S₂ × Y₂ × Z₂)),
    I (tripleProd P₁ P₂) ≤ I P₁ + I P₂
lemma isTripleSubadditive_iff
    (I : ∀ {S Y Z : Type u} [Fintype S] [Fintype Y] [Fintype Z], PMF (S × Y × Z) → ℝ) :
    IsTripleSubadditive I ↔ ∀ {S₁ Y₁ Z₁ S₂ Y₂ Z₂ : Type u} [Fintype S₁] [Fintype Y₁] [Fintype Z₁]
      [Fintype S₂] [Fintype Y₂] [Fintype Z₂] (P₁ : PMF (S₁ × Y₁ × Z₁)) (P₂ : PMF (S₂ × Y₂ × Z₂)),
      I (tripleProd P₁ P₂) ≤ I P₁ + I P₂ := by rfl
/-- Additivity under i.i.d. pairs: `I(P ⊗ P) = 2 * I(P)`. -/
def IsTripleIIDAdditive
    (I : ∀ {S Y Z : Type u} [Fintype S] [Fintype Y] [Fintype Z], PMF (S × Y × Z) → ℝ) : Prop :=
  ∀ {S Y Z : Type u} [Fintype S] [Fintype Y] [Fintype Z] (P : PMF (S × Y × Z)),
    I (tripleProd P P) = 2 * I P
lemma isTripleIIDAdditive_iff
    (I : ∀ {S Y Z : Type u} [Fintype S] [Fintype Y] [Fintype Z], PMF (S × Y × Z) → ℝ) :
    IsTripleIIDAdditive I ↔ ∀ {S Y Z : Type u} [Fintype S] [Fintype Y] [Fintype Z]
      (P : PMF (S × Y × Z)), I (tripleProd P P) = 2 * I P := by rfl

/-- Domain-restricted additivity of a bivariate triple information functional. -/
def IsTripleAdditiveOn
    (U : ∀ {S Y Z : Type u} [Fintype S] [Fintype Y] [Fintype Z], PMF (S × Y × Z) → Prop)
    (I : ∀ {S Y Z : Type u} [Fintype S] [Fintype Y] [Fintype Z], PMF (S × Y × Z) → ℝ) : Prop :=
  ∀ {S₁ Y₁ Z₁ S₂ Y₂ Z₂ : Type u} [Fintype S₁] [Fintype Y₁] [Fintype Z₁] [Fintype S₂]
    [Fintype Y₂] [Fintype Z₂] (P₁ : PMF (S₁ × Y₁ × Z₁)) (P₂ : PMF (S₂ × Y₂ × Z₂)),
    U P₁ → U P₂ → I (tripleProd P₁ P₂) = I P₁ + I P₂
lemma isTripleAdditiveOn_iff
    (U : ∀ {S Y Z : Type u} [Fintype S] [Fintype Y] [Fintype Z], PMF (S × Y × Z) → Prop)
    (I : ∀ {S Y Z : Type u} [Fintype S] [Fintype Y] [Fintype Z], PMF (S × Y × Z) → ℝ) :
    IsTripleAdditiveOn U I ↔ ∀ {S₁ Y₁ Z₁ S₂ Y₂ Z₂ : Type u} [Fintype S₁] [Fintype Y₁] [Fintype Z₁]
      [Fintype S₂] [Fintype Y₂] [Fintype Z₂] (P₁ : PMF (S₁ × Y₁ × Z₁)) (P₂ : PMF (S₂ × Y₂ × Z₂)),
      U P₁ → U P₂ → I (tripleProd P₁ P₂) = I P₁ + I P₂ := by rfl
/-- Domain-restricted superadditivity of a bivariate triple information functional. -/
def IsTripleSuperadditiveOn
    (U : ∀ {S Y Z : Type u} [Fintype S] [Fintype Y] [Fintype Z], PMF (S × Y × Z) → Prop)
    (I : ∀ {S Y Z : Type u} [Fintype S] [Fintype Y] [Fintype Z], PMF (S × Y × Z) → ℝ) : Prop :=
  ∀ {S₁ Y₁ Z₁ S₂ Y₂ Z₂ : Type u} [Fintype S₁] [Fintype Y₁] [Fintype Z₁] [Fintype S₂]
    [Fintype Y₂] [Fintype Z₂] (P₁ : PMF (S₁ × Y₁ × Z₁)) (P₂ : PMF (S₂ × Y₂ × Z₂)),
    U P₁ → U P₂ → I P₁ + I P₂ ≤ I (tripleProd P₁ P₂)
lemma isTripleSuperadditiveOn_iff
    (U : ∀ {S Y Z : Type u} [Fintype S] [Fintype Y] [Fintype Z], PMF (S × Y × Z) → Prop)
    (I : ∀ {S Y Z : Type u} [Fintype S] [Fintype Y] [Fintype Z], PMF (S × Y × Z) → ℝ) :
    IsTripleSuperadditiveOn U I ↔ ∀ {S₁ Y₁ Z₁ S₂ Y₂ Z₂ : Type u} [Fintype S₁] [Fintype Y₁]
      [Fintype Z₁] [Fintype S₂] [Fintype Y₂] [Fintype Z₂] (P₁ : PMF (S₁ × Y₁ × Z₁))
      (P₂ : PMF (S₂ × Y₂ × Z₂)), U P₁ → U P₂ → I P₁ + I P₂ ≤ I (tripleProd P₁ P₂) := by rfl
/-- Domain-restricted subadditivity of a bivariate triple information functional. -/
def IsTripleSubadditiveOn
    (U : ∀ {S Y Z : Type u} [Fintype S] [Fintype Y] [Fintype Z], PMF (S × Y × Z) → Prop)
    (I : ∀ {S Y Z : Type u} [Fintype S] [Fintype Y] [Fintype Z], PMF (S × Y × Z) → ℝ) : Prop :=
  ∀ {S₁ Y₁ Z₁ S₂ Y₂ Z₂ : Type u} [Fintype S₁] [Fintype Y₁] [Fintype Z₁] [Fintype S₂]
    [Fintype Y₂] [Fintype Z₂] (P₁ : PMF (S₁ × Y₁ × Z₁)) (P₂ : PMF (S₂ × Y₂ × Z₂)),
    U P₁ → U P₂ → I (tripleProd P₁ P₂) ≤ I P₁ + I P₂
lemma isTripleSubadditiveOn_iff
    (U : ∀ {S Y Z : Type u} [Fintype S] [Fintype Y] [Fintype Z], PMF (S × Y × Z) → Prop)
    (I : ∀ {S Y Z : Type u} [Fintype S] [Fintype Y] [Fintype Z], PMF (S × Y × Z) → ℝ) :
    IsTripleSubadditiveOn U I ↔ ∀ {S₁ Y₁ Z₁ S₂ Y₂ Z₂ : Type u} [Fintype S₁] [Fintype Y₁]
      [Fintype Z₁] [Fintype S₂] [Fintype Y₂] [Fintype Z₂] (P₁ : PMF (S₁ × Y₁ × Z₁))
      (P₂ : PMF (S₂ × Y₂ × Z₂)), U P₁ → U P₂ → I (tripleProd P₁ P₂) ≤ I P₁ + I P₂ := by rfl
/-- Domain-restricted i.i.d. additivity of a bivariate triple information functional. -/
def IsTripleIIDAdditiveOn
    (U : ∀ {S Y Z : Type u} [Fintype S] [Fintype Y] [Fintype Z], PMF (S × Y × Z) → Prop)
    (I : ∀ {S Y Z : Type u} [Fintype S] [Fintype Y] [Fintype Z], PMF (S × Y × Z) → ℝ) : Prop :=
  ∀ {S Y Z : Type u} [Fintype S] [Fintype Y] [Fintype Z] (P : PMF (S × Y × Z)),
    U P → I (tripleProd P P) = 2 * I P
lemma isTripleIIDAdditiveOn_iff
    (U : ∀ {S Y Z : Type u} [Fintype S] [Fintype Y] [Fintype Z], PMF (S × Y × Z) → Prop)
    (I : ∀ {S Y Z : Type u} [Fintype S] [Fintype Y] [Fintype Z], PMF (S × Y × Z) → ℝ) :
    IsTripleIIDAdditiveOn U I ↔ ∀ {S Y Z : Type u} [Fintype S] [Fintype Y] [Fintype Z]
      (P : PMF (S × Y × Z)), U P → I (tripleProd P P) = 2 * I P := by rfl

section Bridges
variable {I : ∀ {S Y Z : Type u} [Fintype S] [Fintype Y] [Fintype Z], PMF (S × Y × Z) → ℝ}

lemma IsTripleAdditive.isTripleSuperadditive (h : IsTripleAdditive I) :
    IsTripleSuperadditive I := fun P₁ P₂ ↦ (h P₁ P₂).ge
lemma IsTripleAdditive.isTripleSubadditive (h : IsTripleAdditive I) :
    IsTripleSubadditive I := fun P₁ P₂ ↦ (h P₁ P₂).le
lemma IsTripleAdditive.isTripleIIDAdditive (h : IsTripleAdditive I) :
    IsTripleIIDAdditive I := fun P ↦ by
  have hP : I (tripleProd P P) = I P + I P := h P P; linarith
lemma isTripleAdditive_iff_superadditive_and_subadditive :
    IsTripleAdditive I ↔ IsTripleSuperadditive I ∧ IsTripleSubadditive I :=
  ⟨fun h ↦ ⟨h.isTripleSuperadditive, h.isTripleSubadditive⟩,
    fun ⟨h1, h2⟩ _ _ _ _ _ _ _ _ _ _ _ _ P₁ P₂ ↦ le_antisymm (h2 P₁ P₂) (h1 P₁ P₂)⟩
lemma IsTripleAdditive.isTripleAdditiveOn
    (U : ∀ {S Y Z : Type u} [Fintype S] [Fintype Y] [Fintype Z], PMF (S × Y × Z) → Prop)
    (h : IsTripleAdditive I) : IsTripleAdditiveOn U I := fun P₁ P₂ _ _ ↦ h P₁ P₂
lemma IsTripleSuperadditive.isTripleSuperadditiveOn
    (U : ∀ {S Y Z : Type u} [Fintype S] [Fintype Y] [Fintype Z], PMF (S × Y × Z) → Prop)
    (h : IsTripleSuperadditive I) : IsTripleSuperadditiveOn U I := fun P₁ P₂ _ _ ↦ h P₁ P₂
lemma IsTripleSubadditive.isTripleSubadditiveOn
    (U : ∀ {S Y Z : Type u} [Fintype S] [Fintype Y] [Fintype Z], PMF (S × Y × Z) → Prop)
    (h : IsTripleSubadditive I) : IsTripleSubadditiveOn U I := fun P₁ P₂ _ _ ↦ h P₁ P₂
lemma IsTripleIIDAdditive.isTripleIIDAdditiveOn
    (U : ∀ {S Y Z : Type u} [Fintype S] [Fintype Y] [Fintype Z], PMF (S × Y × Z) → Prop)
    (h : IsTripleIIDAdditive I) : IsTripleIIDAdditiveOn U I := fun P _ ↦ h P

private abbrev fin3Family (S Y Z : Type u) : Fin 3 → Type u
  | ⟨0, _⟩ => S | ⟨1, _⟩ => Y | ⟨2, _⟩ => Z

/-- Canonical equivalence identifying three-coordinate dependent tuples with nested triples. -/
def finTripleEquiv (X : Fin 3 → Type u) : (∀ i : Fin 3, X i) ≃ X 0 × X 1 × X 2 where
  toFun x := (x 0, x 1, x 2)
  invFun t i := match i with | ⟨0, _⟩ => t.1 | ⟨1, _⟩ => t.2.1 | ⟨2, _⟩ => t.2.2
  left_inv x := by funext i; fin_cases i <;> rfl
  right_inv _ := rfl
@[simp] lemma finTripleEquiv_apply (X : Fin 3 → Type u) (x : ∀ i : Fin 3, X i) :
    finTripleEquiv X x = (x 0, x 1, x 2) := by rfl

/-- View a triple functional as a three-variable dependent-tuple functional. -/
def nInfoOfTriple
    (I : ∀ {S Y Z : Type u} [Fintype S] [Fintype Y] [Fintype Z], PMF (S × Y × Z) → ℝ)
    {X : Fin 3 → Type u} [∀ i, Fintype (X i)] (P : PMF (∀ i, X i)) : ℝ :=
  I (P.map (finTripleEquiv X))
lemma nInfoOfTriple_def
    (I : ∀ {S Y Z : Type u} [Fintype S] [Fintype Y] [Fintype Z], PMF (S × Y × Z) → ℝ)
    {X : Fin 3 → Type u} [∀ i, Fintype (X i)] (P : PMF (∀ i, X i)) :
    nInfoOfTriple I P = I (P.map (finTripleEquiv X)) := by rfl

private lemma isTripleRel_iff_isNInfoRel_three (R : ℝ → ℝ → ℝ → Prop)
    (I : ∀ {S Y Z : Type u} [Fintype S] [Fintype Y] [Fintype Z], PMF (S × Y × Z) → ℝ) :
    (∀ {S₁ Y₁ Z₁ S₂ Y₂ Z₂ : Type u} [Fintype S₁] [Fintype Y₁] [Fintype Z₁]
        [Fintype S₂] [Fintype Y₂] [Fintype Z₂]
        (P₁ : PMF (S₁ × Y₁ × Z₁)) (P₂ : PMF (S₂ × Y₂ × Z₂)),
        R (I P₁) (I P₂) (I (tripleProd P₁ P₂))) ↔
      (∀ {X Y : Fin 3 → Type u} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
          (P : PMF (∀ i, X i)) (Q : PMF (∀ i, Y i)),
          R (nInfoOfTriple I P) (nInfoOfTriple I Q) (nInfoOfTriple I (nTupleProd P Q))) := by
  have hprod : ∀ {X Y : Fin 3 → Type u} (P : PMF (∀ i, X i)) (Q : PMF (∀ i, Y i)),
      (nTupleProd P Q).map (finTripleEquiv fun i ↦ X i × Y i) =
        tripleProd (P.map (finTripleEquiv X)) (Q.map (finTripleEquiv Y)) := fun P Q ↦ by
    rw [nTupleProd_def, tripleProd_def, PMF.map_comp, ← prod_map_prod, PMF.map_comp]; rfl
  have hsymm : ∀ {X : Fin 3 → Type u} (P : PMF (X 0 × X 1 × X 2)),
      (P.map (finTripleEquiv X).symm).map (finTripleEquiv X) = P := fun {X} P ↦ by
    rw [PMF.map_comp, show ((finTripleEquiv X : _) ∘ (finTripleEquiv X).symm) = id from
      funext (finTripleEquiv X).apply_symm_apply, PMF.map_id]
  refine ⟨fun h X Y _ _ P Q ↦ ?_, fun h S₁ Y₁ Z₁ S₂ Y₂ Z₂ _ _ _ _ _ _ P₁ P₂ ↦ ?_⟩
  · rw [nInfoOfTriple_def, nInfoOfTriple_def, nInfoOfTriple_def, hprod]
    exact h (P.map (finTripleEquiv X)) (Q.map (finTripleEquiv Y))
  · let instX : ∀ i : Fin 3, Fintype (fin3Family S₁ Y₁ Z₁ i) := fun
      | ⟨0, _⟩ => ‹_› | ⟨1, _⟩ => ‹_› | ⟨2, _⟩ => ‹_›
    let instY : ∀ i : Fin 3, Fintype (fin3Family S₂ Y₂ Z₂ i) := fun
      | ⟨0, _⟩ => ‹_› | ⟨1, _⟩ => ‹_› | ⟨2, _⟩ => ‹_›
    have hPQ := @h (fin3Family S₁ Y₁ Z₁) (fin3Family S₂ Y₂ Z₂) instX instY
      (PMF.map (finTripleEquiv (fin3Family S₁ Y₁ Z₁)).symm P₁)
      (PMF.map (finTripleEquiv (fin3Family S₂ Y₂ Z₂)).symm P₂)
    rw [nInfoOfTriple_def, nInfoOfTriple_def, nInfoOfTriple_def, hprod,
      hsymm (X := fin3Family S₁ Y₁ Z₁) P₁, hsymm (X := fin3Family S₂ Y₂ Z₂) P₂] at hPQ
    convert hPQ

/-- A triple functional is additive iff its three-variable tuple lift is `IsNInfoAdditive`. -/
theorem isTripleAdditive_iff_isNInfoAdditive_three
    (I : ∀ {S Y Z : Type u} [Fintype S] [Fintype Y] [Fintype Z], PMF (S × Y × Z) → ℝ) :
    IsTripleAdditive I ↔ IsNInfoAdditive 3 (nInfoOfTriple I) :=
  isTripleRel_iff_isNInfoRel_three (fun a b c ↦ c = a + b) I
/-- A triple functional is superadditive iff its tuple lift is `IsNInfoSuperadditive`. -/
theorem isTripleSuperadditive_iff_isNInfoSuperadditive_three
    (I : ∀ {S Y Z : Type u} [Fintype S] [Fintype Y] [Fintype Z], PMF (S × Y × Z) → ℝ) :
    IsTripleSuperadditive I ↔ IsNInfoSuperadditive 3 (nInfoOfTriple I) :=
  isTripleRel_iff_isNInfoRel_three (fun a b c ↦ a + b ≤ c) I
/-- A triple functional is subadditive iff its tuple lift is `IsNInfoSubadditive`. -/
theorem isTripleSubadditive_iff_isNInfoSubadditive_three
    (I : ∀ {S Y Z : Type u} [Fintype S] [Fintype Y] [Fintype Z], PMF (S × Y × Z) → ℝ) :
    IsTripleSubadditive I ↔ IsNInfoSubadditive 3 (nInfoOfTriple I) :=
  isTripleRel_iff_isNInfoRel_three (fun a b c ↦ c ≤ a + b) I

lemma isTripleAdditive_miSY :
    IsTripleAdditive.{u} (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦ miSY) :=
  fun P₁ P₂ ↦ miSY_tripleProd P₁ P₂
lemma isTripleAdditive_miSZ :
    IsTripleAdditive.{u} (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦ miSZ) :=
  fun P₁ P₂ ↦ miSZ_tripleProd P₁ P₂
lemma isTripleAdditive_miSYZ :
    IsTripleAdditive.{u} (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦ miSYZ) :=
  fun P₁ P₂ ↦ miSYZ_tripleProd P₁ P₂
lemma isTripleAdditive_cmiSYZ :
    IsTripleAdditive.{u} (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦ cmiSYZ) :=
  fun P₁ P₂ ↦ cmiSYZ_tripleProd P₁ P₂
lemma isTripleAdditive_cmiSZY :
    IsTripleAdditive.{u} (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦ cmiSZY) :=
  fun P₁ P₂ ↦ cmiSZY_tripleProd P₁ P₂
end Bridges
end AdditivityDefinitions

section BROJAAdditivity
section
variable {S₁ Y₁ Z₁ S₂ Y₂ Z₂ : Type*}

lemma tripleProd_mem_deltaSet {P₁ Q₁ : PMF (S₁ × Y₁ × Z₁)} {P₂ Q₂ : PMF (S₂ × Y₂ × Z₂)}
    (hQ₁ : Q₁ ∈ deltaSet P₁) (hQ₂ : Q₂ ∈ deltaSet P₂) :
    tripleProd Q₁ Q₂ ∈ deltaSet (tripleProd P₁ P₂) := by
  rw [deltaSet_def, Set.mem_ofPred_eq, margSY_tripleProd, margSY_tripleProd,
    margSZ_tripleProd, margSZ_tripleProd, hQ₁.1, hQ₂.1, hQ₁.2, hQ₂.2]; exact ⟨rfl, rfl⟩

lemma tripleProjFst_mem_deltaSet {P₁ : PMF (S₁ × Y₁ × Z₁)} {P₂ : PMF (S₂ × Y₂ × Z₂)}
    {Q : PMF ((S₁ × S₂) × (Y₁ × Y₂) × (Z₁ × Z₂))} (hQ : Q ∈ deltaSet (tripleProd P₁ P₂)) :
    tripleProjFst Q ∈ deltaSet P₁ := by
  rw [deltaSet_def, Set.mem_ofPred_eq]; refine ⟨?_, ?_⟩
  · rw [margSY_tripleProjFst, hQ.1, margSY_tripleProd, pairProd_def, PMF.map_comp]
    exact prod_map_fst (margSY P₁) (margSY P₂)
  · rw [margSZ_tripleProjFst, hQ.2, margSZ_tripleProd, pairProd_def, PMF.map_comp]
    exact prod_map_fst (margSZ P₁) (margSZ P₂)

lemma tripleProjSnd_mem_deltaSet {P₁ : PMF (S₁ × Y₁ × Z₁)} {P₂ : PMF (S₂ × Y₂ × Z₂)}
    {Q : PMF ((S₁ × S₂) × (Y₁ × Y₂) × (Z₁ × Z₂))} (hQ : Q ∈ deltaSet (tripleProd P₁ P₂)) :
    tripleProjSnd Q ∈ deltaSet P₂ := by
  rw [deltaSet_def, Set.mem_ofPred_eq]; refine ⟨?_, ?_⟩
  · rw [margSY_tripleProjSnd, hQ.1, margSY_tripleProd, pairProd_def, PMF.map_comp]
    exact prod_map_snd (margSY P₁) (margSY P₂)
  · rw [margSZ_tripleProjSnd, hQ.2, margSZ_tripleProd, pairProd_def, PMF.map_comp]
    exact prod_map_snd (margSZ P₁) (margSZ P₂)

private lemma map_sz_of_mem_deltaSet {A : Type*}
    {P₁ : PMF (S₁ × Y₁ × Z₁)} {P₂ : PMF (S₂ × Y₂ × Z₂)}
    {Q : PMF ((S₁ × S₂) × (Y₁ × Y₂) × (Z₁ × Z₂))}
    (hQ : Q ∈ deltaSet (tripleProd P₁ P₂)) (k : (S₁ × Z₁) × (S₂ × Z₂) → A) :
    Q.map (fun x ↦ k ((x.1.1, x.2.2.1), (x.1.2, x.2.2.2))) =
      ((margSZ P₁).prod (margSZ P₂)).map k := by
  rw [show Q.map (fun x ↦ k ((x.1.1, x.2.2.1), (x.1.2, x.2.2.2))) =
      (margSZ Q).map fun w ↦ k ((w.1.1, w.2.1), (w.1.2, w.2.2)) by
      rw [margSZ_def, PMF.map_comp]; rfl,
    hQ.2, margSZ_tripleProd, pairProd_def, PMF.map_comp]; rfl
end

section
variable {S₁ Y₁ Z₁ S₂ Y₂ Z₂ : Type*}
  [Fintype S₁] [Fintype Y₁] [Fintype Z₁] [Fintype S₂] [Fintype Y₂] [Fintype Z₂]

private lemma condEntropyRVReal_map {Ω Ω' A B : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [Fintype A] [Fintype B] [MeasurableSpace A] [MeasurableSpace B] {μ : Measure Ω}
    {f : Ω → Ω'} (hf : Measurable f) {U : Ω' → A} {V : Ω' → B} (hU : Measurable U)
    (hV : Measurable V) :
    condEntropyRVReal U V (μ.map f) = condEntropyRVReal (U ∘ f) (V ∘ f) μ := by
  rw [condEntropyRVReal_def, condEntropyRVReal_def, Measure.map_map (hU.prodMk hV) hf]; rfl

private lemma condEntropyRVReal_prod_pair {Ω A B W : Type*} [MeasurableSpace Ω]
    [Fintype A] [Fintype B] [Fintype W] [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace B] [MeasurableSingletonClass B] [MeasurableSpace W]
    [MeasurableSingletonClass W] {μ : Measure Ω} [IsFiniteMeasure μ] {U : Ω → A} {V : Ω → B}
    {Z : Ω → W} (hU : AEMeasurable U μ) (hV : AEMeasurable V μ) (hZ : AEMeasurable Z μ) :
    condEntropyRVReal (fun x ↦ (U x, V x)) Z μ =
      condEntropyRVReal U Z μ + condEntropyRVReal V (fun x ↦ (U x, Z x)) μ := by
  rw [show condEntropyRVReal (fun x ↦ (U x, V x)) Z μ =
      condEntropyRVReal (fun x ↦ (V x, U x)) Z μ from
    (condEntropyRVReal_comp_equiv_left MeasurableEquiv.prodComm (hU.prodMk hV) hZ).symm]
  exact condEntropyRVReal_prod_left hV hU hZ

private lemma cmiSYZ_map_eq {Ω A B C : Type*} [MeasurableSpace Ω]
    [Fintype A] [Fintype B] [Fintype C] [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace B] [MeasurableSingletonClass B] [MeasurableSpace C]
    [MeasurableSingletonClass C] (Q : PMF Ω) {f : Ω → A × B × C} (hf : Measurable f) :
    cmiSYZ (Q.map f) = condEntropyRVReal (fun x ↦ (f x).1) (fun x ↦ (f x).2.2) Q.toMeasure -
      condEntropyRVReal (fun x ↦ (f x).1) (fun x ↦ ((f x).2.1, (f x).2.2)) Q.toMeasure := by
  rw [cmiSYZ_def, condMutualInfo_eq_condMutualInfoRVReal, (PMF.toMeasure_map f Q hf).symm,
    condMutualInfoRVReal_eq_cond_sub (measurable_of_finite _).aemeasurable
      (measurable_of_finite _).aemeasurable (measurable_of_finite _).aemeasurable,
    condEntropyRVReal_map hf (U := Prod.fst) (V := fun y : A × B × C ↦ y.2.2)
      measurable_fst (measurable_snd.comp measurable_snd),
    condEntropyRVReal_map hf (U := Prod.fst) (V := fun y : A × B × C ↦ (y.2.1, y.2.2))
      measurable_fst ((measurable_fst.comp measurable_snd).prodMk
        (measurable_snd.comp measurable_snd))]; rfl

private lemma condMutualInfoRVReal_eq_zero_of_prod {Ω A B C : Type*} [MeasurableSpace Ω]
    [Fintype A] [Fintype B] [Fintype C] [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace B] [MeasurableSingletonClass B] [MeasurableSpace C]
    [MeasurableSingletonClass C] (Q : PMF Ω) {U : Ω → A} {V : Ω → B} {W : Ω → C}
    (hU : Measurable U) (hV : Measurable V) (hW : Measurable W) (pUW : PMF (A × C)) (pV : PMF B)
    (hmap : Q.map (fun x ↦ (U x, V x, W x)) = (pUW.prod pV).map fun q ↦ (q.1.1, q.2, q.1.2)) :
    condMutualInfoRVReal U V W Q.toMeasure = 0 := by
  have hcmi : condMutualInfoRVReal U V W Q.toMeasure =
      cmiSYZ (Q.map fun x ↦ (U x, V x, W x)) := by
    rw [cmiSYZ_map_eq Q (hU.prodMk (hV.prodMk hW)),
      condMutualInfoRVReal_eq_cond_sub hU.aemeasurable hV.aemeasurable hW.aemeasurable]
  rw [hcmi, cmiSYZ_def, hmap, condMutualInfo_eq_zero_iff]
  intro a b c
  have he : Function.Injective (fun q : (A × C) × B ↦ (q.1.1, q.2, q.1.2)) :=
    fun ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ h ↦ by
      simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩; rfl
  rw [prob_map_injective _ he ((a, c), b), prob_prod,
    show ((pUW.prod pV).map fun q ↦ (q.1.1, q.2, q.1.2)).map (fun x ↦ x.2.2) =
        pUW.map Prod.snd by
      rw [PMF.map_comp, show ((fun x : A × B × C ↦ x.2.2) ∘
        fun q : (A × C) × B ↦ (q.1.1, q.2, q.1.2)) = Prod.snd ∘ Prod.fst from rfl,
        ← PMF.map_comp, prod_map_fst],
    show ((pUW.prod pV).map fun q ↦ (q.1.1, q.2, q.1.2)).map (fun x ↦ (x.1, x.2.2)) = pUW by
      rw [PMF.map_comp]; exact prod_map_fst pUW pV,
    show ((pUW.prod pV).map fun q ↦ (q.1.1, q.2, q.1.2)).map (fun x ↦ (x.2.1, x.2.2)) =
        pV.prod (pUW.map Prod.snd) by
      rw [PMF.map_comp, show ((fun x : A × B × C ↦ (x.2.1, x.2.2)) ∘
        fun q : (A × C) × B ↦ (q.1.1, q.2, q.1.2)) = (Prod.map id Prod.snd) ∘ Prod.swap from rfl,
        ← PMF.map_comp, prod_swap, prod_map_prod, PMF.map_id],
    prob_prod]; ring

private lemma cmiSYZ_tripleProj_le_cmiSYZ
    {P₁ : PMF (S₁ × Y₁ × Z₁)} {P₂ : PMF (S₂ × Y₂ × Z₂)}
    {Q : PMF ((S₁ × S₂) × (Y₁ × Y₂) × (Z₁ × Z₂))} (hQ : Q ∈ deltaSet (tripleProd P₁ P₂)) :
    cmiSYZ (tripleProjFst Q) + cmiSYZ (tripleProjSnd Q) ≤ cmiSYZ Q := by
  let _ : MeasurableSpace S₁ := ⊤; let _ : MeasurableSpace S₂ := ⊤
  let _ : MeasurableSpace Y₁ := ⊤; let _ : MeasurableSpace Y₂ := ⊤
  let _ : MeasurableSpace Z₁ := ⊤; let _ : MeasurableSpace Z₂ := ⊤
  let Ω := (S₁ × S₂) × (Y₁ × Y₂) × (Z₁ × Z₂); let μ : Measure Ω := Q.toMeasure
  let s₁Of : Ω → S₁ := fun x ↦ x.1.1; let s₂Of : Ω → S₂ := fun x ↦ x.1.2
  let y₁Of : Ω → Y₁ := fun x ↦ x.2.1.1; let y₂Of : Ω → Y₂ := fun x ↦ x.2.1.2
  let z₁Of : Ω → Z₁ := fun x ↦ x.2.2.1; let z₂Of : Ω → Z₂ := fun x ↦ x.2.2.2
  let zOf : Ω → Z₁ × Z₂ := fun x ↦ (z₁Of x, z₂Of x)
  let yzOf : Ω → (Y₁ × Y₂) × (Z₁ × Z₂) := fun x ↦ (x.2.1, (z₁Of x, z₂Of x))
  have hcmiQ : cmiSYZ Q = condEntropyRVReal (fun x ↦ (s₁Of x, s₂Of x)) zOf μ -
      condEntropyRVReal (fun x ↦ (s₁Of x, s₂Of x)) yzOf μ := by
    rw [cmiSYZ_def, condMutualInfo_eq_condMutualInfoRVReal]
    exact condMutualInfoRVReal_eq_cond_sub (measurable_of_finite _).aemeasurable
      (measurable_of_finite _).aemeasurable (measurable_of_finite _).aemeasurable
  have hI1 : condMutualInfoRVReal s₁Of z₂Of z₁Of μ = 0 := by
    refine condMutualInfoRVReal_eq_zero_of_prod Q (measurable_of_finite _)
      (measurable_of_finite _) (measurable_of_finite _) (margSZ P₁) (margZ P₂) ?_
    rw [map_sz_of_mem_deltaSet hQ (fun p ↦ (p.1.1, p.2.2, p.1.2)),
      show (fun p : (S₁ × Z₁) × (S₂ × Z₂) ↦ (p.1.1, p.2.2, p.1.2)) =
        (fun q : (S₁ × Z₁) × Z₂ ↦ (q.1.1, q.2, q.1.2)) ∘ Prod.map id Prod.snd from rfl,
      ← PMF.map_comp, prod_map_prod, PMF.map_id, margSZ_snd]
  have hI2 : condMutualInfoRVReal s₂Of (fun x ↦ (s₁Of x, z₁Of x)) z₂Of μ = 0 := by
    refine condMutualInfoRVReal_eq_zero_of_prod Q (measurable_of_finite _)
      (measurable_of_finite _) (measurable_of_finite _) (margSZ P₂) (margSZ P₁) ?_
    rw [map_sz_of_mem_deltaSet hQ (fun p ↦ (p.2.1, p.1, p.2.2)),
      show (fun p : (S₁ × Z₁) × (S₂ × Z₂) ↦ (p.2.1, p.1, p.2.2)) =
        (fun q : (S₂ × Z₂) × (S₁ × Z₁) ↦ (q.1.1, q.2, q.1.2)) ∘ Prod.swap from rfl,
      ← PMF.map_comp, prod_swap]
  have hcond1 : condEntropyRVReal s₁Of zOf μ = condEntropyRVReal s₁Of z₁Of μ := by
    have he := condEntropyRVReal_comp_equiv_right (P := μ) (U := s₁Of) (V := zOf)
      MeasurableEquiv.prodComm (measurable_of_finite _).aemeasurable
      (measurable_of_finite _).aemeasurable
    have hsub := condMutualInfoRVReal_eq_cond_sub (P := μ)
      (measurable_of_finite s₁Of).aemeasurable
      (measurable_of_finite z₂Of).aemeasurable (measurable_of_finite z₁Of).aemeasurable
    change condEntropyRVReal s₁Of (fun x ↦ (z₂Of x, z₁Of x)) μ =
      condEntropyRVReal s₁Of zOf μ at he
    linarith
  have hcond2 : condEntropyRVReal s₂Of (fun x ↦ (s₁Of x, zOf x)) μ =
      condEntropyRVReal s₂Of z₂Of μ := by
    have he := condEntropyRVReal_comp_equiv_right (P := μ) (U := s₂Of)
      (V := fun x ↦ ((s₁Of x, z₁Of x), z₂Of x))
      (MeasurableEquiv.prodAssoc (α := S₁) (β := Z₁) (γ := Z₂))
      (measurable_of_finite _).aemeasurable (measurable_of_finite _).aemeasurable
    have hsub := condMutualInfoRVReal_eq_cond_sub (P := μ)
      (measurable_of_finite s₂Of).aemeasurable
      (measurable_of_finite fun x ↦ (s₁Of x, z₁Of x)).aemeasurable
      (measurable_of_finite z₂Of).aemeasurable
    change condEntropyRVReal s₂Of (fun x ↦ (s₁Of x, zOf x)) μ =
      condEntropyRVReal s₂Of (fun x ↦ ((s₁Of x, z₁Of x), z₂Of x)) μ at he
    linarith
  have hle1 : condEntropyRVReal s₁Of yzOf μ ≤
      condEntropyRVReal s₁Of (fun x ↦ (y₁Of x, z₁Of x)) μ :=
    condEntropyRVReal_le_comp_right (measurable_of_finite s₁Of).aemeasurable
      (measurable_of_finite yzOf).aemeasurable
      (h := fun w : (Y₁ × Y₂) × (Z₁ × Z₂) ↦ (w.1.1, w.2.1)) (measurable_of_finite _)
  have hle2 : condEntropyRVReal s₂Of (fun x ↦ (s₁Of x, yzOf x)) μ ≤
      condEntropyRVReal s₂Of (fun x ↦ (y₂Of x, z₂Of x)) μ :=
    condEntropyRVReal_le_comp_right (measurable_of_finite s₂Of).aemeasurable
      (measurable_of_finite _).aemeasurable
      (h := fun w : S₁ × (Y₁ × Y₂) × (Z₁ × Z₂) ↦ (w.2.1.2, w.2.2.2)) (measurable_of_finite _)
  have hf1 : cmiSYZ (tripleProjFst Q) = condEntropyRVReal s₁Of z₁Of μ -
      condEntropyRVReal s₁Of (fun x ↦ (y₁Of x, z₁Of x)) μ := by
    rw [tripleProjFst_def]; exact cmiSYZ_map_eq Q (measurable_of_finite _)
  have hf2 : cmiSYZ (tripleProjSnd Q) = condEntropyRVReal s₂Of z₂Of μ -
      condEntropyRVReal s₂Of (fun x ↦ (y₂Of x, z₂Of x)) μ := by
    rw [tripleProjSnd_def]; exact cmiSYZ_map_eq Q (measurable_of_finite _)
  linarith [condEntropyRVReal_prod_pair (μ := μ) (measurable_of_finite s₁Of).aemeasurable
      (measurable_of_finite s₂Of).aemeasurable (measurable_of_finite zOf).aemeasurable,
    condEntropyRVReal_prod_pair (μ := μ) (measurable_of_finite s₁Of).aemeasurable
      (measurable_of_finite s₂Of).aemeasurable (measurable_of_finite yzOf).aemeasurable]

/-- Additivity of `UI_BROJA(S; Y \ Z)` under independent products. -/
theorem uIYBROJA_tripleProd (P₁ : PMF (S₁ × Y₁ × Z₁)) (P₂ : PMF (S₂ × Y₂ × Z₂)) :
    uIYBROJA (tripleProd P₁ P₂) = uIYBROJA P₁ + uIYBROJA P₂ := by
  refine le_antisymm ?_ ?_
  · obtain ⟨Q₁, hQ₁mem, hQ₁eq⟩ := exists_isMin_uIYBROJA P₁
    obtain ⟨Q₂, hQ₂mem, hQ₂eq⟩ := exists_isMin_uIYBROJA P₂
    have hle := uIYBROJA_le_cmiSYZ_of_mem (tripleProd_mem_deltaSet hQ₁mem hQ₂mem)
    rw [cmiSYZ_tripleProd, hQ₁eq, hQ₂eq] at hle; exact hle
  · obtain ⟨Q, hQmem, hQeq⟩ := exists_isMin_uIYBROJA (tripleProd P₁ P₂)
    have h1 := uIYBROJA_le_cmiSYZ_of_mem (tripleProjFst_mem_deltaSet hQmem)
    have h2 := uIYBROJA_le_cmiSYZ_of_mem (tripleProjSnd_mem_deltaSet hQmem)
    linarith [cmiSYZ_tripleProj_le_cmiSYZ hQmem]

/-- Additivity of `UI_BROJA(S; Z \ Y)` under independent products. -/
theorem uIZBROJA_tripleProd (P₁ : PMF (S₁ × Y₁ × Z₁)) (P₂ : PMF (S₂ × Y₂ × Z₂)) :
    uIZBROJA (tripleProd P₁ P₂) = uIZBROJA P₁ + uIZBROJA P₂ := by
  rw [uIZBROJA_def, swapYZ_tripleProd, uIYBROJA_tripleProd]; rfl
/-- Additivity of `SI_BROJA` under independent products. -/
theorem sIBROJA_tripleProd (P₁ : PMF (S₁ × Y₁ × Z₁)) (P₂ : PMF (S₂ × Y₂ × Z₂)) :
    sIBROJA (tripleProd P₁ P₂) = sIBROJA P₁ + sIBROJA P₂ := by
  rw [sIBROJA_def, sIBROJA_def, sIBROJA_def, miSY_tripleProd, uIYBROJA_tripleProd]; ring
/-- Additivity of `CI_BROJA` under independent products. -/
theorem cIBROJA_tripleProd (P₁ : PMF (S₁ × Y₁ × Z₁)) (P₂ : PMF (S₂ × Y₂ × Z₂)) :
    cIBROJA (tripleProd P₁ P₂) = cIBROJA P₁ + cIBROJA P₂ := by
  rw [cIBROJA_def, cIBROJA_def, cIBROJA_def, cmiSYZ_tripleProd, uIYBROJA_tripleProd]; ring
end

theorem isTripleAdditive_uIYBROJA :
    IsTripleAdditive.{u} (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦ uIYBROJA) :=
  fun P₁ P₂ ↦ uIYBROJA_tripleProd P₁ P₂
theorem isTripleAdditive_uIZBROJA :
    IsTripleAdditive.{u} (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦ uIZBROJA) :=
  fun P₁ P₂ ↦ uIZBROJA_tripleProd P₁ P₂
theorem isTripleAdditive_sIBROJA :
    IsTripleAdditive.{u} (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦ sIBROJA) :=
  fun P₁ P₂ ↦ sIBROJA_tripleProd P₁ P₂
theorem isTripleAdditive_cIBROJA :
    IsTripleAdditive.{u} (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦ cIBROJA) :=
  fun P₁ P₂ ↦ cIBROJA_tripleProd P₁ P₂
end BROJAAdditivity

section MinAndUIConstructionAdditivity

private lemma min_add_min_lt_min_of_crossing {a₁ b₁ a₂ b₂ c₁ c₂ : ℝ}
    (hc₁ : a₁ + a₂ ≤ c₁) (hc₂ : b₁ + b₂ ≤ c₂) (hab₁ : a₁ < b₁) (hab₂ : b₂ < a₂) :
    min a₁ b₁ + min a₂ b₂ < min c₁ c₂ := by
  rw [min_eq_left hab₁.le, min_eq_right hab₂.le]; exact lt_min (by linarith) (by linarith)

/-- Pointwise minimum of two superadditive triple functionals is superadditive. -/
theorem isTripleSuperadditive_min
    {I₁ I₂ : ∀ {S Y Z : Type u} [Fintype S] [Fintype Y] [Fintype Z], PMF (S × Y × Z) → ℝ}
    (h₁ : IsTripleSuperadditive.{u} I₁) (h₂ : IsTripleSuperadditive.{u} I₂) :
    IsTripleSuperadditive.{u} (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] P ↦
      min (I₁ P) (I₂ P)) :=
  fun P₁ P₂ ↦ le_min ((add_le_add (min_le_left _ _) (min_le_left _ _)).trans (h₁ P₁ P₂))
    ((add_le_add (min_le_right _ _) (min_le_right _ _)).trans (h₂ P₁ P₂))

/-- Domain-restricted pointwise minimum of two superadditive triple functionals is
superadditive. -/
theorem isTripleSuperadditiveOn_min
    {U : ∀ {S Y Z : Type u} [Fintype S] [Fintype Y] [Fintype Z], PMF (S × Y × Z) → Prop}
    {I₁ I₂ : ∀ {S Y Z : Type u} [Fintype S] [Fintype Y] [Fintype Z], PMF (S × Y × Z) → ℝ}
    (h₁ : IsTripleSuperadditiveOn.{u} U I₁) (h₂ : IsTripleSuperadditiveOn.{u} U I₂) :
    IsTripleSuperadditiveOn.{u} U (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] P ↦
      min (I₁ P) (I₂ P)) :=
  fun P₁ P₂ hP₁ hP₂ ↦
    le_min ((add_le_add (min_le_left _ _) (min_le_left _ _)).trans (h₁ P₁ P₂ hP₁ hP₂))
      ((add_le_add (min_le_right _ _) (min_le_right _ _)).trans (h₂ P₁ P₂ hP₁ hP₂))

/-- Pointwise minimum of two superadditive `n`-variable functionals is superadditive. -/
theorem isNInfoSuperadditive_min {n : ℕ}
    {I₁ I₂ : ∀ {X : Fin n → Type u} [∀ i, Fintype (X i)], PMF (∀ i, X i) → ℝ}
    (h₁ : IsNInfoSuperadditive.{u} n I₁) (h₂ : IsNInfoSuperadditive.{u} n I₂) :
    IsNInfoSuperadditive.{u} n (fun P ↦ min (I₁ P) (I₂ P)) :=
  fun P Q ↦ le_min ((add_le_add (min_le_left _ _) (min_le_left _ _)).trans (h₁ P Q))
    ((add_le_add (min_le_right _ _) (min_le_right _ _)).trans (h₂ P Q))

/-- Strict superadditivity of `min(I₁, I₂)` at a crossing pair `(P₁, P₂)`. -/
theorem min_tripleProd_gt_of_crossing
    {I₁ I₂ : ∀ {S Y Z : Type u} [Fintype S] [Fintype Y] [Fintype Z], PMF (S × Y × Z) → ℝ}
    {S₁ Y₁ Z₁ S₂ Y₂ Z₂ : Type u}
    [Fintype S₁] [Fintype Y₁] [Fintype Z₁] [Fintype S₂] [Fintype Y₂] [Fintype Z₂]
    (P₁ : PMF (S₁ × Y₁ × Z₁)) (P₂ : PMF (S₂ × Y₂ × Z₂))
    (h₁ : I₁ P₁ + I₁ P₂ ≤ I₁ (tripleProd P₁ P₂)) (h₂ : I₂ P₁ + I₂ P₂ ≤ I₂ (tripleProd P₁ P₂))
    (hc₁ : I₁ P₁ < I₂ P₁) (hc₂ : I₂ P₂ < I₁ P₂) :
    min (I₁ P₁) (I₂ P₁) + min (I₁ P₂) (I₂ P₂) <
      min (I₁ (tripleProd P₁ P₂)) (I₂ (tripleProd P₁ P₂)) :=
  min_add_min_lt_min_of_crossing h₁ h₂ hc₁ hc₂

/-- Non-additivity of `min(I₁, I₂)` for superadditive triple functionals admitting a crossing
pair. -/
theorem not_isTripleAdditive_min_of_crossing
    {I₁ I₂ : ∀ {S Y Z : Type u} [Fintype S] [Fintype Y] [Fintype Z], PMF (S × Y × Z) → ℝ}
    (h₁ : IsTripleSuperadditive.{u} I₁) (h₂ : IsTripleSuperadditive.{u} I₂)
    {S₁ Y₁ Z₁ S₂ Y₂ Z₂ : Type u}
    [Fintype S₁] [Fintype Y₁] [Fintype Z₁] [Fintype S₂] [Fintype Y₂] [Fintype Z₂]
    (P₁ : PMF (S₁ × Y₁ × Z₁)) (P₂ : PMF (S₂ × Y₂ × Z₂))
    (hc₁ : I₁ P₁ < I₂ P₁) (hc₂ : I₂ P₂ < I₁ P₂) :
    ¬ IsTripleAdditive.{u} (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] P ↦
      min (I₁ P) (I₂ P)) := fun hadd ↦ by
  linarith [min_tripleProd_gt_of_crossing P₁ P₂ (h₁ P₁ P₂) (h₂ P₁ P₂) hc₁ hc₂, hadd P₁ P₂]

/-- Domain-restricted non-additivity of `min(I₁, I₂)` at a crossing pair in `U`. -/
theorem not_isTripleAdditiveOn_min_of_crossing
    {U : ∀ {S Y Z : Type u} [Fintype S] [Fintype Y] [Fintype Z], PMF (S × Y × Z) → Prop}
    {I₁ I₂ : ∀ {S Y Z : Type u} [Fintype S] [Fintype Y] [Fintype Z], PMF (S × Y × Z) → ℝ}
    (h₁ : IsTripleSuperadditiveOn.{u} U I₁) (h₂ : IsTripleSuperadditiveOn.{u} U I₂)
    {S₁ Y₁ Z₁ S₂ Y₂ Z₂ : Type u}
    [Fintype S₁] [Fintype Y₁] [Fintype Z₁] [Fintype S₂] [Fintype Y₂] [Fintype Z₂]
    (P₁ : PMF (S₁ × Y₁ × Z₁)) (P₂ : PMF (S₂ × Y₂ × Z₂))
    (hP₁ : U P₁) (hP₂ : U P₂) (hc₁ : I₁ P₁ < I₂ P₁) (hc₂ : I₂ P₂ < I₁ P₂) :
    ¬ IsTripleAdditiveOn.{u} U (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] P ↦
      min (I₁ P) (I₂ P)) := fun hadd ↦ by
  linarith [min_tripleProd_gt_of_crossing P₁ P₂ (h₁ P₁ P₂ hP₁ hP₂) (h₂ P₁ P₂ hP₁ hP₂) hc₁ hc₂,
    hadd P₁ P₂ hP₁ hP₂]

/-- Non-additivity of `min(I₁, I₂)` for superadditive `n`-variable functionals admitting a
crossing pair. -/
theorem not_isNInfoAdditive_min_of_crossing {n : ℕ}
    {I₁ I₂ : ∀ {X : Fin n → Type u} [∀ i, Fintype (X i)], PMF (∀ i, X i) → ℝ}
    (h₁ : IsNInfoSuperadditive.{u} n I₁) (h₂ : IsNInfoSuperadditive.{u} n I₂)
    {X Y : Fin n → Type u} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    (P : PMF (∀ i, X i)) (Q : PMF (∀ i, Y i)) (hc₁ : I₁ P < I₂ P) (hc₂ : I₂ Q < I₁ Q) :
    ¬ IsNInfoAdditive.{u} n (fun P ↦ min (I₁ P) (I₂ P)) := fun hadd ↦ by
  linarith [min_add_min_lt_min_of_crossing (h₁ P Q) (h₂ P Q) hc₁ hc₂, hadd P Q]

/-- Subadditivity of `UI_δ(S; Y \ Z)` when `δ_Y` and `δ_Z` are subadditive. -/
theorem uiConstrY_subadditive
    {δY δZ : ∀ {S Y Z : Type u} [Fintype S] [Fintype Y] [Fintype Z], PMF (S × Y × Z) → ℝ}
    (hδY : IsTripleSubadditive.{u} δY) (hδZ : IsTripleSubadditive.{u} δZ) :
    IsTripleSubadditive.{u} (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦
      uiConstrY δY δZ) := by
  intro S₁ Y₁ Z₁ S₂ Y₂ Z₂ _ _ _ _ _ _ P₁ P₂; dsimp only
  rw [uiConstrY_def, uiConstrY_def, uiConstrY_def, miSY_tripleProd, miSZ_tripleProd]
  refine max_le ((hδY P₁ P₂).trans (add_le_add (le_max_left _ _) (le_max_left _ _))) ?_
  linarith [hδZ P₁ P₂, le_max_right (δY P₁) (δZ P₁ + miSY P₁ - miSZ P₁),
    le_max_right (δY P₂) (δZ P₂ + miSY P₂ - miSZ P₂)]

/-- Subadditivity of `UI_δ(S; Z \ Y)` when `δ_Y` and `δ_Z` are subadditive. -/
theorem uiConstrZ_subadditive
    {δY δZ : ∀ {S Y Z : Type u} [Fintype S] [Fintype Y] [Fintype Z], PMF (S × Y × Z) → ℝ}
    (hδY : IsTripleSubadditive.{u} δY) (hδZ : IsTripleSubadditive.{u} δZ) :
    IsTripleSubadditive.{u} (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦
      uiConstrZ δY δZ) := by
  intro S₁ Y₁ Z₁ S₂ Y₂ Z₂ _ _ _ _ _ _ P₁ P₂; dsimp only
  rw [uiConstrZ_def, uiConstrZ_def, uiConstrZ_def, miSY_tripleProd, miSZ_tripleProd]
  refine max_le ((hδZ P₁ P₂).trans (add_le_add (le_max_left _ _) (le_max_left _ _))) ?_
  linarith [hδY P₁ P₂, le_max_right (δZ P₁) (δY P₁ + miSZ P₁ - miSY P₁),
    le_max_right (δZ P₂) (δY P₂ + miSZ P₂ - miSY P₂)]

/-- Superadditivity of `SI_δ` when `δ_Y` and `δ_Z` are subadditive. -/
theorem sIConstr_superadditive
    {δY δZ : ∀ {S Y Z : Type u} [Fintype S] [Fintype Y] [Fintype Z], PMF (S × Y × Z) → ℝ}
    (hδY : IsTripleSubadditive.{u} δY) (hδZ : IsTripleSubadditive.{u} δZ) :
    IsTripleSuperadditive.{u} (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦
      sIConstr δY δZ) := by
  intro S₁ Y₁ Z₁ S₂ Y₂ Z₂ _ _ _ _ _ _ P₁ P₂; dsimp only
  rw [sIConstr_def, sIConstr_def, sIConstr_def, miSY_tripleProd, miSZ_tripleProd]
  refine le_min ?_ ?_
  · linarith [hδY P₁ P₂, min_le_left (miSY P₁ - δY P₁) (miSZ P₁ - δZ P₁),
      min_le_left (miSY P₂ - δY P₂) (miSZ P₂ - δZ P₂)]
  · linarith [hδZ P₁ P₂, min_le_right (miSY P₁ - δY P₁) (miSZ P₁ - δZ P₁),
      min_le_right (miSY P₂ - δY P₂) (miSZ P₂ - δZ P₂)]

/-- Superadditivity of `CI_δ` when `δ_Y` and `δ_Z` are subadditive. -/
theorem cIConstr_superadditive
    {δY δZ : ∀ {S Y Z : Type u} [Fintype S] [Fintype Y] [Fintype Z], PMF (S × Y × Z) → ℝ}
    (hδY : IsTripleSubadditive.{u} δY) (hδZ : IsTripleSubadditive.{u} δZ) :
    IsTripleSuperadditive.{u} (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦
      cIConstr δY δZ) := by
  intro S₁ Y₁ Z₁ S₂ Y₂ Z₂ _ _ _ _ _ _ P₁ P₂; dsimp only
  rw [cIConstr_def, cIConstr_def, cIConstr_def, cmiSYZ_tripleProd, cmiSZY_tripleProd]
  refine le_min ?_ ?_
  · linarith [hδY P₁ P₂, min_le_left (cmiSYZ P₁ - δY P₁) (cmiSZY P₁ - δZ P₁),
      min_le_left (cmiSYZ P₂ - δY P₂) (cmiSZY P₂ - δZ P₂)]
  · linarith [hδZ P₁ P₂, min_le_right (cmiSYZ P₁ - δY P₁) (cmiSZY P₁ - δZ P₁),
      min_le_right (cmiSYZ P₂ - δY P₂) (cmiSZY P₂ - δZ P₂)]

/-- Repaired non-additivity of the UI construction: if `δ_Y, δ_Z` are subadditive and the two
arguments `I(S; Y) - δ_Y` and `I(S; Z) - δ_Z` cross on a pair `(P₁, P₂)`, then none of
`UI_δ(S; Y \ Z)`, `UI_δ(S; Z \ Y)`, `SI_δ`, `CI_δ` is additive. -/
theorem not_isTripleAdditive_uiConstr_of_crossing
    {δY δZ : ∀ {S Y Z : Type u} [Fintype S] [Fintype Y] [Fintype Z], PMF (S × Y × Z) → ℝ}
    (hδY : IsTripleSubadditive.{u} δY) (hδZ : IsTripleSubadditive.{u} δZ)
    {S₁ Y₁ Z₁ S₂ Y₂ Z₂ : Type u}
    [Fintype S₁] [Fintype Y₁] [Fintype Z₁] [Fintype S₂] [Fintype Y₂] [Fintype Z₂]
    (P₁ : PMF (S₁ × Y₁ × Z₁)) (P₂ : PMF (S₂ × Y₂ × Z₂))
    (hc₁ : miSY P₁ - δY P₁ < miSZ P₁ - δZ P₁) (hc₂ : miSZ P₂ - δZ P₂ < miSY P₂ - δY P₂) :
    ¬ IsTripleAdditive.{u} (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦ uiConstrY δY δZ) ∧
    ¬ IsTripleAdditive.{u} (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦ uiConstrZ δY δZ) ∧
    ¬ IsTripleAdditive.{u} (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦ sIConstr δY δZ) ∧
    ¬ IsTripleAdditive.{u} (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦
      cIConstr δY δZ) := by
  have hsI_gt : sIConstr δY δZ P₁ + sIConstr δY δZ P₂ < sIConstr δY δZ (tripleProd P₁ P₂) := by
    rw [sIConstr_def, sIConstr_def, sIConstr_def]
    refine min_add_min_lt_min_of_crossing ?_ ?_ hc₁ hc₂
    · rw [miSY_tripleProd]; linarith [hδY P₁ P₂]
    · rw [miSZ_tripleProd]; linarith [hδZ P₁ P₂]
  have hsz : ∀ {S Y Z : Type u} [Fintype S] [Fintype Y] [Fintype Z] (P : PMF (S × Y × Z)),
      sIConstr δY δZ P = miSZ P - uiConstrZ δY δZ P := fun P ↦ by
    have hc := isConsistentUI_uiConstr (S := _) (Y := _) (Z := _) δY δZ P
    linarith [sIConstr_eq_miSY_sub_uiConstrY δY δZ P]
  refine ⟨fun hadd ↦ ?_, fun hadd ↦ ?_, fun hadd ↦ ?_, fun hadd ↦ ?_⟩
  · have hui := hadd P₁ P₂; dsimp only at hui
    linarith [sIConstr_eq_miSY_sub_uiConstrY δY δZ P₁, sIConstr_eq_miSY_sub_uiConstrY δY δZ P₂,
      sIConstr_eq_miSY_sub_uiConstrY δY δZ (tripleProd P₁ P₂), miSY_tripleProd P₁ P₂]
  · have hui := hadd P₁ P₂; dsimp only at hui
    linarith [hsz P₁, hsz P₂, hsz (tripleProd P₁ P₂), miSZ_tripleProd P₁ P₂]
  · linarith [hadd P₁ P₂]
  · have hcI := hadd P₁ P₂; dsimp only at hcI
    linarith [cIConstr_eq_cmiSYZ_sub_uiConstrY δY δZ P₁,
      cIConstr_eq_cmiSYZ_sub_uiConstrY δY δZ P₂,
      cIConstr_eq_cmiSYZ_sub_uiConstrY δY δZ (tripleProd P₁ P₂),
      sIConstr_eq_miSY_sub_uiConstrY δY δZ P₁, sIConstr_eq_miSY_sub_uiConstrY δY δZ P₂,
      sIConstr_eq_miSY_sub_uiConstrY δY δZ (tripleProd P₁ P₂),
      cmiSYZ_tripleProd P₁ P₂, miSY_tripleProd P₁ P₂]

/-- Additivity of `UI_δ(S; Y \ Z)` under i.i.d. pairs when `δ_Y` and `δ_Z` are i.i.d.-additive. -/
theorem uiConstrY_iidAdditive
    {δY δZ : ∀ {S Y Z : Type u} [Fintype S] [Fintype Y] [Fintype Z], PMF (S × Y × Z) → ℝ}
    (hδY : IsTripleIIDAdditive.{u} δY) (hδZ : IsTripleIIDAdditive.{u} δZ) :
    IsTripleIIDAdditive.{u} (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦
      uiConstrY δY δZ) := by
  intro S Y Z _ _ _ P; dsimp only
  rw [uiConstrY_def, uiConstrY_def, show δY (tripleProd P P) = 2 * δY P from hδY P,
    show δZ (tripleProd P P) = 2 * δZ P from hδZ P, miSY_tripleProd, miSZ_tripleProd,
    show 2 * δZ P + (miSY P + miSY P) - (miSZ P + miSZ P) =
      2 * (δZ P + miSY P - miSZ P) by ring, ← mul_max_of_nonneg _ _ (by norm_num)]

/-- Additivity of `UI_δ(S; Z \ Y)` under i.i.d. pairs when `δ_Y` and `δ_Z` are i.i.d.-additive. -/
theorem uiConstrZ_iidAdditive
    {δY δZ : ∀ {S Y Z : Type u} [Fintype S] [Fintype Y] [Fintype Z], PMF (S × Y × Z) → ℝ}
    (hδY : IsTripleIIDAdditive.{u} δY) (hδZ : IsTripleIIDAdditive.{u} δZ) :
    IsTripleIIDAdditive.{u} (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦
      uiConstrZ δY δZ) := by
  intro S Y Z _ _ _ P; dsimp only
  rw [uiConstrZ_def, uiConstrZ_def, show δY (tripleProd P P) = 2 * δY P from hδY P,
    show δZ (tripleProd P P) = 2 * δZ P from hδZ P, miSY_tripleProd, miSZ_tripleProd,
    show 2 * δY P + (miSZ P + miSZ P) - (miSY P + miSY P) =
      2 * (δY P + miSZ P - miSY P) by ring, ← mul_max_of_nonneg _ _ (by norm_num)]

/-- Additivity of `SI_δ` under i.i.d. pairs when `δ_Y` and `δ_Z` are i.i.d.-additive. -/
theorem sIConstr_iidAdditive
    {δY δZ : ∀ {S Y Z : Type u} [Fintype S] [Fintype Y] [Fintype Z], PMF (S × Y × Z) → ℝ}
    (hδY : IsTripleIIDAdditive.{u} δY) (hδZ : IsTripleIIDAdditive.{u} δZ) :
    IsTripleIIDAdditive.{u} (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦
      sIConstr δY δZ) := by
  intro S Y Z _ _ _ P; dsimp only
  rw [sIConstr_def, sIConstr_def, show δY (tripleProd P P) = 2 * δY P from hδY P,
    show δZ (tripleProd P P) = 2 * δZ P from hδZ P, miSY_tripleProd, miSZ_tripleProd,
    show miSY P + miSY P - 2 * δY P = 2 * (miSY P - δY P) by ring,
    show miSZ P + miSZ P - 2 * δZ P = 2 * (miSZ P - δZ P) by ring,
    ← mul_min_of_nonneg _ _ (by norm_num)]

/-- Additivity of `CI_δ` under i.i.d. pairs when `δ_Y` and `δ_Z` are i.i.d.-additive. -/
theorem cIConstr_iidAdditive
    {δY δZ : ∀ {S Y Z : Type u} [Fintype S] [Fintype Y] [Fintype Z], PMF (S × Y × Z) → ℝ}
    (hδY : IsTripleIIDAdditive.{u} δY) (hδZ : IsTripleIIDAdditive.{u} δZ) :
    IsTripleIIDAdditive.{u} (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦
      cIConstr δY δZ) := by
  intro S Y Z _ _ _ P; dsimp only
  rw [cIConstr_def, cIConstr_def, show δY (tripleProd P P) = 2 * δY P from hδY P,
    show δZ (tripleProd P P) = 2 * δZ P from hδZ P, cmiSYZ_tripleProd, cmiSZY_tripleProd,
    show cmiSYZ P + cmiSYZ P - 2 * δY P = 2 * (cmiSYZ P - δY P) by ring,
    show cmiSZY P + cmiSZY P - 2 * δZ P = 2 * (cmiSZY P - δZ P) by ring,
    ← mul_min_of_nonneg _ _ (by norm_num)]

end MinAndUIConstructionAdditivity
end Papers.arxiv_2204_10982
