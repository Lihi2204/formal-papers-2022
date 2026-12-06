module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimpy Chauhan, Indivar Gupta, Rashmi Verma,
   "Characteristic properties of $\sigma$-A-nuclei of a quasigroup", arXiv:2205.00234,
   https://arxiv.org/abs/2205.00234. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_00234.PermAndNuclei
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Algebra.Group.Subgroup.Defs

import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group

/-!
# Quasigroup Isostrophies, Autostrophies, and $\sigma$-A-Nuclei

Core definitions and foundational results from Section 2 of *Characteristic properties of
$\sigma$-A-nuclei of a quasigroup* (`arXiv:2205.00234`): the isostrophism group
$S_3 \ltimes \mathrm{Sym}(Q)^3$, parastrophes, isotopes, isostrophes, Belousov's conjugation theorem
for autostrophy groups, A-nuclei, $\sigma$-A-nuclei, component sets, and Remark 1.

## Main declarations
- `Isostrophism`, `parastrophe`, `groupoidIsotope`, `isotope`, `isostrophe`, `isostrophe_one`,
  `isostrophe_mul`: the isostrophism group, general groupoid isotopes, and right action on
  `Quasigroup Q`.
- `groupoidAutotopySubgroup`, `autotopySubgroup`, `autotopySubgroup_eq_groupoid`,
  `autostrophySubgroup`, `autostrophySubgroup_isostrophe`, `autostrophySubgroupEquiv`:
  groupoid/quasigroup autotopy and autostrophy subgroups and Belousov's conjugation theorem.
- `sigmaANucleus`, `sigmaANucleusComp`, `aNucleusSubgroup`, `aNucleusCompSubgroup`,
  `mem_sigmaANucleus_inv_iff`, `sigmaANucleus_nonempty_iff_inv`: $\sigma$-A-nuclei, component sets,
  subgroup structure at $\sigma = \varepsilon$, and Remark 1.

## Source correspondence
`main.tex` (`arXiv:2205.00234`, Section 2):
- Parastrophes (lines 87–95): `parastrophe`, `mulRel_parastrophe`.
- Definition 2 (lines 139–149): `groupoidIsotope`, `groupoidIsotope_bijective_trans`, `isotope`,
  `isotope_toMul`, `groupoidAutotopySubgroup`, `autotopySubgroup`, `autotopySubgroup_eq_groupoid`.
- Definition 3 (lines 155–201): `Isostrophism`, `permuteTriple`, `isostrophe`, `isostrophe_mul`,
  `autostrophySubgroup`.
- Theorem 1 (lines 205–207): `autostrophySubgroup_isostrophe`, `autostrophySubgroupEquiv`.
- Definition 6 (lines 228–237): `aNucleusSubgroup`, `aNucleusCompSubgroup`.
- Definition 7 (lines 270–281): `sigmaANucleus`, `sigmaANucleusComp`,
  `sigmaANucleusComp_fixedIdx_of_nonempty`.
- Remark 1 (lines 284–294): `mem_sigmaANucleus_inv_iff`, `sigmaANucleus_nonempty_iff_inv`.

## Formalization Notes
- The paper uses left-to-right composition in both $S_3$ and $\mathrm{Sym}(Q)$ across its tables,
  proofs, and Section 4; accordingly we model the consistent right action
  `isostrophe q θ = isotope (parastrophe q θ.perm) θ.triple`. See `README.md#formalization-notes`
  for details on lines 92–93, 142, 162, 198, 281, and 285.
-/

public section

namespace Papers.arxiv_2205_00234

open scoped Pointwise

/-! ### The Isostrophism Group $S_3 \ltimes \mathrm{Sym}(Q)^3$ -/

/-- Action of $\tau \in S_3$ on $R = (\alpha_1, \alpha_2, \alpha_3)$:
$R^\tau = (\alpha_{\tau^{-1} 1}, \alpha_{\tau^{-1} 2}, \alpha_{\tau^{-1} 3})$ (line 155). -/
def permuteTriple {Q : Type*} (R : Fin 3 → RPerm Q) (τ : Perm3) : Fin 3 → RPerm Q :=
  fun i ↦ R (τ⁻¹.unop i)

@[simp] theorem permuteTriple_apply {Q : Type*} (R : Fin 3 → RPerm Q) (τ : Perm3) (i : Fin 3) :
    permuteTriple R τ i = R (τ⁻¹.unop i) := (rfl)

@[simp] theorem permuteTriple_one {Q : Type*} (R : Fin 3 → RPerm Q) :
    permuteTriple R 1 = R := by
  funext i; rfl

@[simp] theorem permuteTriple_mul {Q : Type*} (R : Fin 3 → RPerm Q) (σ τ : Perm3) :
    permuteTriple (permuteTriple R σ) τ = permuteTriple R (σ * τ) := by
  funext i
  simp only [permuteTriple_apply, mul_inv_rev, MulOpposite.unop_mul, Equiv.Perm.mul_apply]

/-- An isostrophism $\theta = (\sigma, (\alpha_1, \alpha_2, \alpha_3))$ on a carrier `Q`
(Definition 3, lines 159–201). -/
@[ext]
structure Isostrophism (Q : Type*) where
  /-- The parastrophe permutation $\sigma \in S_3$. -/
  perm : Perm3
  /-- The triple of permutations $R = (\alpha_1, \alpha_2, \alpha_3)$ indexed by `Fin 3`. -/
  triple : Fin 3 → RPerm Q

namespace Isostrophism

variable {Q : Type*}

/-- The group structure on `Isostrophism Q` given by $(\sigma, R)(\tau, S) = (\sigma\tau, R^\tau S)$
(equation (3), line 174). -/
instance instGroup : Group (Isostrophism Q) where
  mul θ₁ θ₂ := ⟨θ₁.perm * θ₂.perm, fun i ↦ permuteTriple θ₁.triple θ₂.perm i * θ₂.triple i⟩
  one := ⟨1, fun _ ↦ 1⟩
  inv θ := ⟨θ.perm⁻¹, fun i ↦ (θ.triple (θ.perm.unop i))⁻¹⟩
  mul_assoc θ₁ θ₂ θ₃ := by
    ext i
    · exact mul_assoc θ₁.perm θ₂.perm θ₃.perm
    · change (θ₁.triple (θ₂.perm⁻¹.unop (θ₃.perm⁻¹.unop i)) * θ₂.triple (θ₃.perm⁻¹.unop i)) *
        θ₃.triple i =
        θ₁.triple ((θ₂.perm * θ₃.perm)⁻¹.unop i) * (θ₂.triple (θ₃.perm⁻¹.unop i) * θ₃.triple i)
      simp only [mul_inv_rev, MulOpposite.unop_mul, Equiv.Perm.mul_apply, mul_assoc]
  one_mul θ := by
    ext i
    · exact one_mul θ.perm
    · exact one_mul (θ.triple i)
  mul_one θ := by
    ext i
    · exact mul_one θ.perm
    · change θ.triple ((1 : Perm3)⁻¹.unop i) * 1 = θ.triple i
      simp only [inv_one, MulOpposite.unop_one, Equiv.Perm.coe_one, id_eq, mul_one]
  inv_mul_cancel θ := by
    ext i
    · exact inv_mul_cancel θ.perm
    · change (θ.triple (θ.perm.unop (θ.perm⁻¹.unop i)))⁻¹ * θ.triple i = 1
      simp only [perm3_unop_inv_apply, inv_mul_cancel]

@[simp] theorem one_perm : (1 : Isostrophism Q).perm = 1 := rfl
@[simp] theorem one_triple (i : Fin 3) : (1 : Isostrophism Q).triple i = 1 := rfl

@[simp] theorem mul_perm (θ₁ θ₂ : Isostrophism Q) : (θ₁ * θ₂).perm = θ₁.perm * θ₂.perm := (rfl)

@[simp] theorem mul_triple (θ₁ θ₂ : Isostrophism Q) (i : Fin 3) :
    (θ₁ * θ₂).triple i = θ₁.triple (θ₂.perm⁻¹.unop i) * θ₂.triple i := (rfl)

@[simp] theorem inv_perm (θ : Isostrophism Q) : θ⁻¹.perm = θ.perm⁻¹ := (rfl)

@[simp] theorem inv_triple (θ : Isostrophism Q) (i : Fin 3) :
    θ⁻¹.triple i = (θ.triple (θ.perm.unop i))⁻¹ := (rfl)

@[simp] theorem inv_mk (σ : Perm3) (R : Fin 3 → RPerm Q) :
    (⟨σ, R⟩ : Isostrophism Q)⁻¹ = ⟨σ⁻¹, fun i ↦ (R (σ.unop i))⁻¹⟩ := (rfl)

/-- Explicit component formula for conjugation $\theta \varphi \theta^{-1}$ (cf. Proof of Theorem 4,
lines 715–717). -/
theorem conj_perm (θ φ : Isostrophism Q) :
    (θ * φ * θ⁻¹).perm = θ.perm * φ.perm * θ.perm⁻¹ := (rfl)

/-- Explicit component formula for $(\theta \varphi \theta^{-1})_{\tau^{-1} i} =
\alpha_{\sigma^{-1} i} \varphi_i \alpha_i^{-1}$ (line 717). -/
theorem conj_triple_apply_inv (θ φ : Isostrophism Q) (i : Fin 3) :
    (θ * φ * θ⁻¹).triple (θ.perm⁻¹.unop i) =
      θ.triple (φ.perm⁻¹.unop i) * φ.triple i * (θ.triple i)⁻¹ := by
  simp only [mul_triple, inv_perm, inv_inv, inv_triple, perm3_unop_inv_apply]

/-- Explicit component formula for $(\theta^{-1} \psi \theta)_i =
\alpha_{\sigma^{-1} i}^{-1} \psi_{\tau^{-1} i} \alpha_i$ where
$\sigma = \tau^{-1} \psi.\mathrm{perm} \tau$ (line 749). -/
theorem inv_conj_triple (θ ψ : Isostrophism Q) (i : Fin 3) :
    (θ⁻¹ * ψ * θ).triple i =
      (θ.triple ((θ⁻¹ * ψ * θ).perm⁻¹.unop i))⁻¹ * ψ.triple (θ.perm⁻¹.unop i) * θ.triple i := by
  simp only [mul_triple, mul_perm, inv_perm, inv_triple, mul_inv_rev, inv_inv,
    perm3_mul_unop_apply]

/-- Pure isotopy embedding `R ↦ (1, R)` into `Isostrophism Q`. -/
def ofTriple (R : Fin 3 → RPerm Q) : Isostrophism Q := ⟨1, R⟩

/-- Pure parastrophe embedding `σ ↦ (σ, (1, 1, 1))` into `Isostrophism Q`. -/
def ofPerm (σ : Perm3) : Isostrophism Q := ⟨σ, fun _ ↦ 1⟩

@[simp] theorem ofTriple_perm (R : Fin 3 → RPerm Q) : (ofTriple R).perm = 1 := (rfl)
@[simp] theorem ofTriple_triple (R : Fin 3 → RPerm Q) (i : Fin 3) :
    (ofTriple R).triple i = R i := (rfl)

@[simp] theorem ofPerm_perm (σ : Perm3) : (ofPerm (Q := Q) σ).perm = σ := (rfl)
@[simp] theorem ofPerm_triple (σ : Perm3) (i : Fin 3) : (ofPerm (Q := Q) σ).triple i = 1 := (rfl)

@[simp] theorem ofPerm_one : ofPerm (Q := Q) 1 = 1 := (rfl)

@[simp] theorem ofPerm_mul (σ τ : Perm3) :
    ofPerm (Q := Q) (σ * τ) = ofPerm σ * ofPerm τ := by
  ext i <;> simp only [ofPerm_perm, ofPerm_triple, mul_perm, mul_triple, mul_one]

@[simp] theorem ofPerm_inv (σ : Perm3) :
    (ofPerm (Q := Q) σ)⁻¹ = ofPerm σ⁻¹ := by
  ext i <;> simp only [ofPerm_perm, ofPerm_triple, inv_perm, inv_triple, inv_one]

end Isostrophism

/-! ### Parastrophes, Isotopes, and Isostrophes of a Quasigroup -/

section IsostropheAction

variable {Q : Type*}

/-- The `(1 2)`-parastrophe (opposite multiplication): $a *^{(1\,2)} b = b * a$. -/
@[instance_reducible]
private def parastrophe12 (q : Quasigroup Q) : Quasigroup Q where
  mul a b := qmul q b a
  ldiv a c := q.rdiv c a
  rdiv c b := q.ldiv b c
  mul_ldiv_cancel a c := qmul_rdiv_mul_cancel q c a
  ldiv_mul_cancel a b := qmul_mul_rdiv_cancel q b a
  rdiv_mul_cancel c b := qmul_mul_ldiv_cancel q b c
  mul_rdiv_cancel a b := qmul_ldiv_mul_cancel q b a

/-- The `(1 3)`-parastrophe (right division): $a *^{(1\,3)} b = \mathrm{rdiv}\; a\; b$. -/
@[instance_reducible]
private def parastrophe13 (q : Quasigroup Q) : Quasigroup Q where
  mul a b := q.rdiv a b
  ldiv a c := q.ldiv c a
  rdiv c b := qmul q c b
  mul_ldiv_cancel a c := (qmul_rdiv_eq_iff q).mpr (qmul_mul_ldiv_cancel q c a)
  ldiv_mul_cancel a b := (qmul_ldiv_eq_iff q).mpr (qmul_rdiv_mul_cancel q a b)
  rdiv_mul_cancel c b := qmul_mul_rdiv_cancel q c b
  mul_rdiv_cancel a b := qmul_rdiv_mul_cancel q a b

/-- The `(2 3)`-parastrophe (left division): $a *^{(2\,3)} b = \mathrm{ldiv}\; a\; b$. -/
@[instance_reducible]
private def parastrophe23 (q : Quasigroup Q) : Quasigroup Q where
  mul a b := q.ldiv a b
  ldiv a c := qmul q a c
  rdiv c b := q.rdiv b c
  mul_ldiv_cancel a c := qmul_ldiv_mul_cancel q a c
  ldiv_mul_cancel a b := qmul_mul_ldiv_cancel q a b
  rdiv_mul_cancel c b := (qmul_ldiv_eq_iff q).mpr (qmul_rdiv_mul_cancel q b c)
  mul_rdiv_cancel a b := (qmul_rdiv_eq_iff q).mpr (qmul_mul_ldiv_cancel q a b)

/-- The `(1 2 3)`-parastrophe: $a *^{(1\,2\,3)} b = \mathrm{ldiv}\; b\; a$
(so $z *^{(1\,2\,3)} x = y \iff x * y = z$). -/
@[instance_reducible]
private def parastrophe123 (q : Quasigroup Q) : Quasigroup Q where
  mul a b := q.ldiv b a
  ldiv a c := q.rdiv a c
  rdiv c b := qmul q b c
  mul_ldiv_cancel a c := (qmul_ldiv_eq_iff q).mpr (qmul_rdiv_mul_cancel q a c)
  ldiv_mul_cancel a b := (qmul_rdiv_eq_iff q).mpr (qmul_mul_ldiv_cancel q b a)
  rdiv_mul_cancel c b := qmul_ldiv_mul_cancel q b c
  mul_rdiv_cancel a b := qmul_mul_ldiv_cancel q b a

/-- The `(1 3 2)`-parastrophe: $a *^{(1\,3\,2)} b = \mathrm{rdiv}\; b\; a$
(so $y *^{(1\,3\,2)} z = x \iff x * y = z$). -/
@[instance_reducible]
private def parastrophe132 (q : Quasigroup Q) : Quasigroup Q where
  mul a b := q.rdiv b a
  ldiv a c := qmul q c a
  rdiv c b := q.ldiv c b
  mul_ldiv_cancel a c := qmul_mul_rdiv_cancel q c a
  ldiv_mul_cancel a b := qmul_rdiv_mul_cancel q b a
  rdiv_mul_cancel c b := (qmul_rdiv_eq_iff q).mpr (qmul_mul_ldiv_cancel q c b)
  mul_rdiv_cancel a b := (qmul_ldiv_eq_iff q).mpr (qmul_rdiv_mul_cancel q b a)

/-- The $\sigma$-parastrophe $(Q, *^\sigma)$ of a quasigroup $(Q, *)$ for $\sigma \in S_3$.
Satisfies `mulRel (parastrophe q σ) x ↔ mulRel q (fun j ↦ x (σ.unop j))`. -/
@[instance_reducible]
def parastrophe (q : Quasigroup Q) (σ : Perm3) : Quasigroup Q :=
  if σ = 1 then q
  else if σ = perm12 then parastrophe12 q
  else if σ = perm13 then parastrophe13 q
  else if σ = perm23 then parastrophe23 q
  else if σ = perm123 then parastrophe123 q
  else parastrophe132 q

/-- Characterization of the multiplication relation of `parastrophe q σ`. -/
theorem mulRel_parastrophe (q : Quasigroup Q) (σ : Perm3) (x : Fin 3 → Q) :
    mulRel (parastrophe q σ) x ↔ mulRel q (fun j ↦ x (σ.unop j)) := by
  rcases perm3_eq_cases σ with rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [parastrophe, ↓reduceIte, mulRel_iff, MulOpposite.unop_one, Equiv.Perm.coe_one, id_eq]
  · simp only [parastrophe, perm12_ne_one, ↓reduceIte, mulRel_iff,
      perm12_unop_0, perm12_unop_1, perm12_unop_2]
    rw [qmul_def (parastrophe12 q)]
    exact Iff.rfl
  · simp only [parastrophe, perm13_ne_one, perm13_ne_perm12, ↓reduceIte,
      mulRel_iff, perm13_unop_0, perm13_unop_1, perm13_unop_2]
    rw [qmul_def (parastrophe13 q)]
    exact qmul_rdiv_eq_iff q
  · simp only [parastrophe, perm23_ne_one, perm23_ne_perm12, perm23_ne_perm13, ↓reduceIte,
      mulRel_iff, perm23_unop_0, perm23_unop_1, perm23_unop_2]
    rw [qmul_def (parastrophe23 q)]
    exact qmul_ldiv_eq_iff q
  · simp only [parastrophe, perm123_ne_one, perm123_ne_perm12, perm123_ne_perm13,
      perm123_ne_perm23, ↓reduceIte, mulRel_iff, perm123_unop_0, perm123_unop_1, perm123_unop_2]
    rw [qmul_def (parastrophe123 q)]
    exact qmul_ldiv_eq_iff q
  · simp only [parastrophe, perm132_ne_one, perm132_ne_perm12, perm132_ne_perm13,
      perm132_ne_perm23, perm132_ne_perm123, ↓reduceIte, mulRel_iff, perm132_unop_0,
      perm132_unop_1, perm132_unop_2]
    rw [qmul_def (parastrophe132 q)]
    exact qmul_rdiv_eq_iff q

@[simp] theorem parastrophe_one (q : Quasigroup Q) : parastrophe q 1 = q :=
  quasigroup_ext_mulRel fun x ↦ by simp only [mulRel_parastrophe, MulOpposite.unop_one,
    Equiv.Perm.coe_one, id_eq]

/-- Composition law $(*^\sigma)^\tau = *^{\sigma\tau}$ for parastrophes (line 176). -/
theorem parastrophe_mul (q : Quasigroup Q) (σ τ : Perm3) :
    parastrophe (parastrophe q σ) τ = parastrophe q (σ * τ) := by
  apply quasigroup_ext_mulRel
  intro x
  simp only [mulRel_parastrophe, MulOpposite.unop_mul, Equiv.Perm.mul_apply]

/-- The isotopic image $(G, *) R$ of an arbitrary groupoid `(Q, *)` (`[Mul Q]`) under a permutation
triple $R = (\alpha_1, \alpha_2, \alpha_3)$ in right-action form:
$\alpha_1(x) \circ \alpha_2(y) = \alpha_3(x * y)$, i.e.
$u \circ v = \alpha_3(\alpha_1^{-1}(u) * \alpha_2^{-1}(v))$ (Definition 2, lines 139–147). -/
@[instance_reducible]
def groupoidIsotope {Q : Type*} [Mul Q] (R : Fin 3 → RPerm Q) : Mul Q where
  mul u v := (R 2).unop (((R 0).unop.symm u) * ((R 1).unop.symm v))

/-- Explicit multiplication formula for `groupoidIsotope R`. -/
theorem groupoidIsotope_mul {Q : Type*} [Mul Q] (R : Fin 3 → RPerm Q) (u v : Q) :
    @Mul.mul Q (groupoidIsotope R) u v =
      (R 2).unop (((R 0).unop.symm u) * ((R 1).unop.symm v)) := (rfl)

private theorem mul_ext {Q : Type*} {m₁ m₂ : Mul Q}
    (h : ∀ u v : Q, @Mul.mul Q m₁ u v = @Mul.mul Q m₂ u v) : m₁ = m₂ := by
  cases m₁; cases m₂; congr; funext u v; exact h u v

/-- Identity law for `groupoidIsotope` on `[Mul Q]`. -/
@[simp] theorem groupoidIsotope_one {Q : Type*} [m : Mul Q] :
    groupoidIsotope (1 : Fin 3 → RPerm Q) = m :=
  mul_ext fun _ _ ↦ rfl

/-- Composition law for `groupoidIsotope` under component-wise left-to-right multiplication. -/
theorem groupoidIsotope_mul_triple {Q : Type*} [m : Mul Q] (R S : Fin 3 → RPerm Q) :
    @groupoidIsotope Q (@groupoidIsotope Q m R) S = @groupoidIsotope Q m (R * S) := by
  apply mul_ext
  intro u v
  change (S 2).unop ((R 2).unop
      (((R 0).unop.symm ((S 0).unop.symm u)) * ((R 1).unop.symm ((S 1).unop.symm v)))) =
    ((R * S) 2).unop ((((R * S) 0).unop.symm u) * (((R * S) 1).unop.symm v))
  simp only [Pi.mul_apply, rperm_mul_unop_apply, rperm_unop_symm_apply_mul]

/-- An isotopic image of a groupoid with bijective left and right translations (line 114 and
line 147) again has bijective left and right translations. -/
theorem groupoidIsotope_bijective_trans {Q : Type*} [Mul Q] (R : Fin 3 → RPerm Q)
    (hL : ∀ c : Q, Function.Bijective (fun x : Q ↦ c * x))
    (hR : ∀ c : Q, Function.Bijective (fun x : Q ↦ x * c)) :
    (∀ c : Q, Function.Bijective (fun x : Q ↦ @Mul.mul Q (groupoidIsotope R) c x)) ∧
      (∀ c : Q, Function.Bijective (fun x : Q ↦ @Mul.mul Q (groupoidIsotope R) x c)) := by
  constructor <;> intro c
  · have hfn : (fun x : Q ↦ @Mul.mul Q (groupoidIsotope R) c x) =
        (R 2).unop ∘ (fun x : Q ↦ ((R 0).unop.symm c) * x) ∘ (R 1).unop.symm :=
      funext fun _ ↦ rfl
    rw [hfn]
    exact (R 2).unop.bijective.comp ((hL ((R 0).unop.symm c)).comp (R 1).unop.symm.bijective)
  · have hfn : (fun x : Q ↦ @Mul.mul Q (groupoidIsotope R) x c) =
        (R 2).unop ∘ (fun x : Q ↦ x * ((R 1).unop.symm c)) ∘ (R 0).unop.symm :=
      funext fun _ ↦ rfl
    rw [hfn]
    exact (R 2).unop.bijective.comp ((hR ((R 1).unop.symm c)).comp (R 0).unop.symm.bijective)

/-- The isotopic image $(Q, *) R$ of a quasigroup $(Q, *)$ under a permutation triple
$R = (\alpha_1, \alpha_2, \alpha_3)$ in right-action form:
$\alpha_1(x) \circ \alpha_2(y) = \alpha_3(x * y)$, i.e.
$u \circ v = \alpha_3(\alpha_1^{-1}(u) * \alpha_2^{-1}(v))$ (Definition 2, lines 139–147). -/
@[instance_reducible]
def isotope (q : Quasigroup Q) (R : Fin 3 → RPerm Q) : Quasigroup Q where
  mul u v := (R 2).unop (qmul q ((R 0).unop.symm u) ((R 1).unop.symm v))
  ldiv u w := (R 1).unop (q.ldiv ((R 0).unop.symm u) ((R 2).unop.symm w))
  rdiv w v := (R 0).unop (q.rdiv ((R 2).unop.symm w) ((R 1).unop.symm v))
  mul_ldiv_cancel u w := by
    change (R 2).unop (qmul q ((R 0).unop.symm u)
      ((R 1).unop.symm ((R 1).unop (q.ldiv ((R 0).unop.symm u) ((R 2).unop.symm w))))) = w
    rw [Equiv.symm_apply_apply, qmul_mul_ldiv_cancel, Equiv.apply_symm_apply]
  ldiv_mul_cancel u v := by
    change (R 1).unop (q.ldiv ((R 0).unop.symm u)
      ((R 2).unop.symm ((R 2).unop (qmul q ((R 0).unop.symm u) ((R 1).unop.symm v))))) = v
    rw [Equiv.symm_apply_apply, qmul_ldiv_mul_cancel, Equiv.apply_symm_apply]
  rdiv_mul_cancel w v := by
    change (R 2).unop (qmul q ((R 0).unop.symm
      ((R 0).unop (q.rdiv ((R 2).unop.symm w) ((R 1).unop.symm v)))) ((R 1).unop.symm v)) = w
    rw [Equiv.symm_apply_apply, qmul_rdiv_mul_cancel, Equiv.apply_symm_apply]
  mul_rdiv_cancel u v := by
    change (R 0).unop (q.rdiv ((R 2).unop.symm ((R 2).unop
      (qmul q ((R 0).unop.symm u) ((R 1).unop.symm v)))) ((R 1).unop.symm v)) = u
    rw [Equiv.symm_apply_apply, qmul_mul_rdiv_cancel, Equiv.apply_symm_apply]

/-- Explicit multiplication formula for `isotope q R`. -/
theorem qmul_isotope (q : Quasigroup Q) (R : Fin 3 → RPerm Q) (u v : Q) :
    qmul (isotope q R) u v = (R 2).unop (qmul q ((R 0).unop.symm u) ((R 1).unop.symm v)) := by
  rw [qmul_def (isotope q R)]
  rfl

/-- The underlying multiplication of `isotope q R` agrees with `groupoidIsotope` on `q.toMul`. -/
theorem isotope_toMul (q : Quasigroup Q) (R : Fin 3 → RPerm Q) :
    (isotope q R).toMul = @groupoidIsotope Q q.toMul R :=
  mul_ext fun u v ↦ by
    rw [← qmul_def (isotope q R), qmul_isotope, qmul_def q]
    rfl

/-- Characterization of the multiplication relation of `isotope q R`. -/
theorem mulRel_isotope (q : Quasigroup Q) (R : Fin 3 → RPerm Q) (x : Fin 3 → Q) :
    mulRel (isotope q R) x ↔ mulRel q (fun i ↦ (R i).unop.symm (x i)) := by
  simp only [mulRel_iff, qmul_isotope]
  exact (Equiv.eq_symm_apply (R 2).unop).symm

/-- The isostrophic image $(Q, *) \theta = ((Q, *)^\sigma) R$ of a quasigroup $(Q, *)$ under
$\theta = (\sigma, R)$ (Definition 3, lines 159–169). -/
@[instance_reducible]
def isostrophe (q : Quasigroup Q) (θ : Isostrophism Q) : Quasigroup Q :=
  isotope (parastrophe q θ.perm) θ.triple

theorem isostrophe_def (q : Quasigroup Q) (θ : Isostrophism Q) :
    isostrophe q θ = isotope (parastrophe q θ.perm) θ.triple := (rfl)

/-- Backward characterization of the multiplication relation of `isostrophe q θ`. -/
theorem mulRel_isostrophe (q : Quasigroup Q) (θ : Isostrophism Q) (x : Fin 3 → Q) :
    mulRel (isostrophe q θ) x ↔
      mulRel q (fun j ↦ (θ.triple (θ.perm.unop j)).unop.symm (x (θ.perm.unop j))) := by
  simp only [isostrophe_def, mulRel_isotope, mulRel_parastrophe]

/-- Forward characterization of the multiplication relation of `isostrophe q θ`:
$x_1 * x_2 = x_3 \iff \alpha_1(x_{\sigma^{-1} 1}) \circ \alpha_2(x_{\sigma^{-1} 2}) =
\alpha_3(x_{\sigma^{-1} 3})$. -/
theorem mulRel_isostrophe_iff (q : Quasigroup Q) (θ : Isostrophism Q) (x : Fin 3 → Q) :
    mulRel q x ↔
      mulRel (isostrophe q θ) (fun i ↦ (θ.triple i).unop (x (θ.perm⁻¹.unop i))) := by
  rw [mulRel_isostrophe]
  simp only [Equiv.symm_apply_apply, perm3_inv_unop_apply]

@[simp] theorem isostrophe_ofPerm (q : Quasigroup Q) (σ : Perm3) :
    isostrophe q (Isostrophism.ofPerm σ) = parastrophe q σ := by
  apply quasigroup_ext_mulRel
  intro x
  simp only [mulRel_isostrophe, Isostrophism.ofPerm_perm, Isostrophism.ofPerm_triple,
    ← rperm_inv_unop_apply, inv_one, rperm_one_unop_apply, mulRel_parastrophe]

@[simp] theorem isostrophe_ofTriple (q : Quasigroup Q) (R : Fin 3 → RPerm Q) :
    isostrophe q (Isostrophism.ofTriple R) = isotope q R := by
  apply quasigroup_ext_mulRel
  intro x
  simp only [mulRel_isostrophe, Isostrophism.ofTriple_perm, Isostrophism.ofTriple_triple,
    MulOpposite.unop_one, Equiv.Perm.coe_one, id_eq, mulRel_isotope]

/-- Identity law for the right action of `Isostrophism Q` on `Quasigroup Q`. -/
@[simp] theorem isostrophe_one (q : Quasigroup Q) : isostrophe q 1 = q := by
  apply quasigroup_ext_mulRel
  intro x
  simp only [mulRel_isostrophe, Isostrophism.one_perm, Isostrophism.one_triple,
    MulOpposite.unop_one, Equiv.Perm.coe_one, id_eq]
  have hfun : (fun j ↦ (1 : Equiv.Perm Q).symm (x j)) = x := funext fun _ ↦ rfl
  rw [hfun]

/-- Composition law $(A \cdot \theta_1) \cdot \theta_2 = A \cdot (\theta_1 \theta_2)$ for the right
action of `Isostrophism Q` on `Quasigroup Q` (equation (3), lines 174–176). -/
theorem isostrophe_mul (q : Quasigroup Q) (θ₁ θ₂ : Isostrophism Q) :
    isostrophe (isostrophe q θ₁) θ₂ = isostrophe q (θ₁ * θ₂) := by
  apply quasigroup_ext_mulRel
  intro x
  rw [mulRel_isostrophe, mulRel_isostrophe, mulRel_isostrophe]
  have hfun :
      (fun j ↦ (θ₁.triple (θ₁.perm.unop j)).unop.symm
        ((θ₂.triple (θ₂.perm.unop (θ₁.perm.unop j))).unop.symm
          (x (θ₂.perm.unop (θ₁.perm.unop j))))) =
      (fun j ↦ ((θ₁ * θ₂).triple ((θ₁ * θ₂).perm.unop j)).unop.symm
        (x ((θ₁ * θ₂).perm.unop j))) := by
    funext j
    simp only [Isostrophism.mul_perm, Isostrophism.mul_triple, perm3_mul_unop_apply,
      perm3_inv_unop_apply, rperm_unop_symm_apply_mul]
  rw [hfun]

end IsostropheAction

/-! ### Autotopy Group, Autostrophy Group, and Theorem 1 (Belousov) -/

section AutostrophyGroup

variable {Q : Type*}

/-- The autostrophy group $\mathrm{Aus}(Q, *)$ of a quasigroup $(Q, *)$ (line 201). -/
def autostrophySubgroup (q : Quasigroup Q) : Subgroup (Isostrophism Q) where
  carrier := {θ | isostrophe q θ = q}
  one_mem' := isostrophe_one q
  mul_mem' {θ₁ θ₂} h₁ h₂ := by
    change isostrophe q (θ₁ * θ₂) = q
    rw [← isostrophe_mul, h₁, h₂]
  inv_mem' {θ} h := by
    change isostrophe q θ⁻¹ = q
    calc isostrophe q θ⁻¹ = isostrophe (isostrophe q θ) θ⁻¹ := by rw [h]
      _ = isostrophe q (θ * θ⁻¹) := isostrophe_mul q θ θ⁻¹
      _ = q := by rw [mul_inv_cancel, isostrophe_one]

@[simp] theorem mem_autostrophySubgroup (q : Quasigroup Q) (θ : Isostrophism Q) :
    θ ∈ autostrophySubgroup q ↔ isostrophe q θ = q := Iff.rfl

/-- Explicit equational criterion for $\theta = (\sigma, R) \in \mathrm{Aus}(Q, *)$:
for all $x_1, x_2, x_3$, if $x_1 * x_2 = x_3$ then
$\alpha_1(x_{\sigma^{-1} 1}) * \alpha_2(x_{\sigma^{-1} 2}) = \alpha_3(x_{\sigma^{-1} 3})$. -/
theorem mem_autostrophySubgroup_iff (q : Quasigroup Q) (θ : Isostrophism Q) :
    θ ∈ autostrophySubgroup q ↔
      ∀ x : Fin 3 → Q, mulRel q x →
        mulRel q (fun i ↦ (θ.triple i).unop (x (θ.perm⁻¹.unop i))) := by
  rw [mem_autostrophySubgroup]
  constructor
  · intro h x hx
    have := (mulRel_isostrophe_iff q θ x).mp hx
    rwa [h] at this
  · intro h
    apply quasigroup_ext_mulRel
    intro y
    constructor
    · intro hy
      rw [mulRel_isostrophe] at hy
      have h1 := h _ hy
      have h2 :
          (fun i ↦ (θ.triple i).unop
            ((θ.triple (θ.perm.unop (θ.perm⁻¹.unop i))).unop.symm
              (y (θ.perm.unop (θ.perm⁻¹.unop i))))) = y := by
        funext i
        simp only [perm3_unop_inv_apply, Equiv.apply_symm_apply]
      rwa [h2] at h1
    · intro hy
      rw [mulRel_isostrophe]
      have h' : ∀ a b : Q,
          mulRel (isostrophe q θ) ![a, b, qmul q a b] ↔ mulRel q ![a, b, qmul q a b] := by
        intro a b
        have hrel : mulRel q ![a, b, qmul q a b] := by
          simp only [mulRel_iff, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        let z := qmul (isostrophe q θ) a b
        have hz : mulRel (isostrophe q θ) ![a, b, z] := by
          simp only [mulRel_iff, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, z]
        rw [mulRel_isostrophe] at hz
        have hqz := h _ hz
        have hsimp :
            (fun i ↦ (θ.triple i).unop
              ((θ.triple (θ.perm.unop (θ.perm⁻¹.unop i))).unop.symm
                (![a, b, z] (θ.perm.unop (θ.perm⁻¹.unop i))))) = ![a, b, z] := by
          funext i
          simp only [perm3_unop_inv_apply, Equiv.apply_symm_apply]
        rw [hsimp] at hqz
        simp only [mulRel_iff, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hqz
        have hzeq : z = qmul q a b := hqz.symm
        constructor
        · intro _; exact hrel
        · intro _
          rw [mulRel_iff]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          exact hzeq
      have hy_eq : y = ![y 0, y 1, qmul q (y 0) (y 1)] := by
        funext i
        fin_cases i
        · rfl
        · rfl
        · exact ((mulRel_iff q y).mp hy).symm
      rw [hy_eq, ← mulRel_isostrophe]
      exact (h' (y 0) (y 1)).mpr (by rw [← hy_eq]; exact hy)

/-- The autotopy group $\mathrm{Avt}(G, *)$ of an arbitrary groupoid `(Q, *)` (`[Mul Q]`,
line 149): permutation triples $R = (\alpha_1, \alpha_2, \alpha_3)$ such that
`groupoidIsotope R = ‹Mul Q›`, i.e., $\alpha_1 x * \alpha_2 y = \alpha_3(x * y)$. -/
def groupoidAutotopySubgroup {Q : Type*} [m : Mul Q] : Subgroup (Fin 3 → RPerm Q) where
  carrier := {R | groupoidIsotope R = m}
  one_mem' := groupoidIsotope_one
  mul_mem' {R S} hR hS := by
    change groupoidIsotope (R * S) = m
    rw [← groupoidIsotope_mul_triple, hR, hS]
  inv_mem' {R} hR := by
    change groupoidIsotope R⁻¹ = m
    calc groupoidIsotope R⁻¹
        = @groupoidIsotope Q (@groupoidIsotope Q m R) R⁻¹ := by rw [hR]
      _ = groupoidIsotope (R * R⁻¹) := groupoidIsotope_mul_triple R R⁻¹
      _ = m := by rw [mul_inv_cancel, groupoidIsotope_one]

/-- Membership in `groupoidAutotopySubgroup` is equivalent to
$\alpha_1 x * \alpha_2 y = \alpha_3(x * y)$ for all $x, y \in Q$ (line 149). -/
theorem mem_groupoidAutotopySubgroup_iff {Q : Type*} [Mul Q] (R : Fin 3 → RPerm Q) :
    R ∈ groupoidAutotopySubgroup (Q := Q) ↔
      ∀ x y : Q, (R 0).unop x * (R 1).unop y = (R 2).unop (x * y) := by
  change groupoidIsotope R = ‹Mul Q› ↔ _
  constructor
  · intro h x y
    have heq := congrArg (fun (m' : Mul Q) ↦
      @Mul.mul Q m' ((R 0).unop x) ((R 1).unop y)) h
    simp only [groupoidIsotope_mul, Equiv.symm_apply_apply] at heq
    exact heq.symm
  · intro h
    apply mul_ext
    intro u v
    rw [groupoidIsotope_mul]
    have h' := h ((R 0).unop.symm u) ((R 1).unop.symm v)
    simp only [Equiv.apply_symm_apply] at h'
    exact h'.symm

/-- The autotopy group $\mathrm{Avt}(Q, *)$ of a quasigroup $(Q, *)$ (line 149): triples
$R = (\alpha_1, \alpha_2, \alpha_3)$ such that $\alpha_1 x * \alpha_2 y = \alpha_3(x * y)$. -/
def autotopySubgroup (q : Quasigroup Q) : Subgroup (Fin 3 → RPerm Q) where
  carrier := {R | isotope q R = q}
  one_mem' := by
    change isotope q 1 = q
    rw [← isostrophe_ofTriple]
    exact isostrophe_one q
  mul_mem' {R S} hR hS := by
    change isotope q (R * S) = q
    have hmul : Isostrophism.ofTriple (R * S) =
        Isostrophism.ofTriple R * Isostrophism.ofTriple S := by
      ext i
      · simp only [Isostrophism.ofTriple_perm, Isostrophism.mul_perm, mul_one]
      · simp only [Isostrophism.ofTriple_triple, Isostrophism.mul_triple,
          Isostrophism.ofTriple_perm, inv_one, MulOpposite.unop_one, Equiv.Perm.coe_one, id_eq,
          Pi.mul_apply]
    calc isotope q (R * S)
        = isostrophe q (Isostrophism.ofTriple (R * S)) := (isostrophe_ofTriple q (R * S)).symm
      _ = isostrophe q (Isostrophism.ofTriple R * Isostrophism.ofTriple S) := by rw [hmul]
      _ = isostrophe (isostrophe q (Isostrophism.ofTriple R)) (Isostrophism.ofTriple S) :=
          (isostrophe_mul q _ _).symm
      _ = isostrophe (isotope q R) (Isostrophism.ofTriple S) := by rw [isostrophe_ofTriple q R]
      _ = isotope q S := by rw [hR, isostrophe_ofTriple]
      _ = q := hS
  inv_mem' {R} hR := by
    change isotope q R⁻¹ = q
    have hinv : Isostrophism.ofTriple R⁻¹ = (Isostrophism.ofTriple R)⁻¹ := by
      ext i
      · simp only [Isostrophism.ofTriple_perm, Isostrophism.inv_perm, inv_one]
      · simp only [Isostrophism.ofTriple_triple, Isostrophism.inv_triple,
          Isostrophism.ofTriple_perm, MulOpposite.unop_one, Equiv.Perm.coe_one, id_eq,
          Pi.inv_apply]
    have hmem : Isostrophism.ofTriple R ∈ autostrophySubgroup q := by
      rw [mem_autostrophySubgroup, isostrophe_ofTriple]; exact hR
    have hmem' := (autostrophySubgroup q).inv_mem hmem
    rwa [← hinv, mem_autostrophySubgroup, isostrophe_ofTriple] at hmem'

/-- Membership in `autotopySubgroup q` is equivalent to $\alpha_1 x * \alpha_2 y = \alpha_3(x * y)$
for all $x, y \in Q$. -/
theorem mem_autotopySubgroup_iff (q : Quasigroup Q) (R : Fin 3 → RPerm Q) :
    R ∈ autotopySubgroup q ↔
      ∀ x y : Q, qmul q ((R 0).unop x) ((R 1).unop y) = (R 2).unop (qmul q x y) := by
  have h1 : R ∈ autotopySubgroup q ↔ Isostrophism.ofTriple R ∈ autostrophySubgroup q := by
    change isotope q R = q ↔ isostrophe q (Isostrophism.ofTriple R) = q
    rw [isostrophe_ofTriple]
  rw [h1, mem_autostrophySubgroup_iff]
  constructor
  · intro h x y
    have := h ![x, y, qmul q x y] (by
      simp only [mulRel_iff, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val])
    simpa only [mulRel_iff, Isostrophism.ofTriple_perm, Isostrophism.ofTriple_triple, inv_one,
      MulOpposite.unop_one, Equiv.Perm.coe_one, id_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] using this
  · intro h x hx
    simp only [mulRel_iff, Isostrophism.ofTriple_perm, Isostrophism.ofTriple_triple, inv_one,
      MulOpposite.unop_one, Equiv.Perm.coe_one, id_eq] at hx ⊢
    rw [← hx]
    exact h (x 0) (x 1)

/-- For a quasigroup `q`, `autotopySubgroup q` coincides with `groupoidAutotopySubgroup` on
`q.toMul`. -/
theorem autotopySubgroup_eq_groupoid (q : Quasigroup Q) :
    autotopySubgroup q = @groupoidAutotopySubgroup Q q.toMul := by
  ext R
  rw [mem_autotopySubgroup_iff, mem_groupoidAutotopySubgroup_iff]
  simp only [qmul_def]
  rfl

/-- Theorem 1 (Belousov, lines 205–207), membership form:
if $(Q, \circ) = (Q, *) \theta$ then $\varphi \in \mathrm{Aus}(Q, \circ)$ iff
$\theta \varphi \theta^{-1} \in \mathrm{Aus}(Q, *)$. -/
theorem mem_autostrophySubgroup_isostrophe_iff (q : Quasigroup Q) (θ φ : Isostrophism Q) :
    φ ∈ autostrophySubgroup (isostrophe q θ) ↔ θ * φ * θ⁻¹ ∈ autostrophySubgroup q := by
  simp only [mem_autostrophySubgroup]
  constructor
  · intro h
    rw [← isostrophe_mul, ← isostrophe_mul, h, isostrophe_mul, mul_inv_cancel, isostrophe_one]
  · intro h
    calc isostrophe (isostrophe q θ) φ
        = isostrophe q (θ * φ) := isostrophe_mul q θ φ
      _ = isostrophe q ((θ * φ * θ⁻¹) * θ) := by rw [mul_assoc, inv_mul_cancel, mul_one]
      _ = isostrophe (isostrophe q (θ * φ * θ⁻¹)) θ := (isostrophe_mul q _ θ).symm
      _ = isostrophe q θ := by rw [h]

/-- Theorem 1 (Belousov, lines 205–207), set-conjugation form:
if $(Q, \circ) = (Q, *) \theta$, then
$\mathrm{Aus}(Q, \circ) = \theta^{-1} \mathrm{Aus}(Q, *) \theta$. -/
theorem autostrophySubgroup_isostrophe (q : Quasigroup Q) (θ : Isostrophism Q) :
    (autostrophySubgroup (isostrophe q θ) : Set (Isostrophism Q)) =
      {θ⁻¹} * (autostrophySubgroup q : Set (Isostrophism Q)) * {θ} := by
  ext φ
  simp only [SetLike.mem_coe, mem_autostrophySubgroup_isostrophe_iff, Set.mem_mul,
    Set.mem_singleton_iff]
  constructor
  · intro h
    refine ⟨θ⁻¹ * (θ * φ * θ⁻¹), ⟨θ⁻¹, rfl, θ * φ * θ⁻¹, h, rfl⟩, θ, rfl, ?_⟩
    group
  · rintro ⟨_, ⟨_, rfl, ψ, hψ, rfl⟩, _, rfl, rfl⟩
    simpa only [mul_assoc, mul_inv_cancel, mul_one, mul_inv_cancel_left] using hψ

/-- Group isomorphism $\mathrm{Aus}(Q, *) \simeq^* \mathrm{Aus}(Q, *)\theta$ given by conjugation
$\psi \mapsto \theta^{-1} \psi \theta$ (consequence of Theorem 1). -/
def autostrophySubgroupEquiv (q : Quasigroup Q) (θ : Isostrophism Q) :
    autostrophySubgroup q ≃* autostrophySubgroup (isostrophe q θ) where
  toFun ψ := ⟨θ⁻¹ * ψ.1 * θ, by
    rw [mem_autostrophySubgroup_isostrophe_iff]
    simpa only [mul_assoc, mul_inv_cancel, mul_one, mul_inv_cancel_left] using ψ.2⟩
  invFun φ := ⟨θ * φ.1 * θ⁻¹, (mem_autostrophySubgroup_isostrophe_iff q θ φ.1).mp φ.2⟩
  left_inv ψ := by
    ext : 1
    simp only [mul_assoc, mul_inv_cancel, mul_one, mul_inv_cancel_left]
  right_inv φ := by
    ext : 1
    simp only [mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left]
  map_mul' ψ₁ ψ₂ := by
    ext : 1
    simp only [Subgroup.coe_mul, mul_assoc, mul_inv_cancel_left]

@[simp] theorem autostrophySubgroupEquiv_apply (q : Quasigroup Q) (θ : Isostrophism Q)
    (ψ : autostrophySubgroup q) :
    (autostrophySubgroupEquiv q θ ψ : Isostrophism Q) = θ⁻¹ * ψ.1 * θ := (rfl)

@[simp] theorem autostrophySubgroupEquiv_symm_apply (q : Quasigroup Q) (θ : Isostrophism Q)
    (φ : autostrophySubgroup (isostrophe q θ)) :
    ((autostrophySubgroupEquiv q θ).symm φ : Isostrophism Q) = θ * φ.1 * θ⁻¹ := (rfl)

end AutostrophyGroup

/-! ### $\sigma$-A-Nuclei, Component Sets, A-Nucleus Subgroups, and Remark 1 -/

section SigmaANucleus

variable {Q : Type*}

/-- The `u`-type $\sigma$-A-nucleus $\prescript{\sigma}{} N_u^A$ of a quasigroup `(Q, *)`
(Definition 7, lines 270–278): the set of all autostrophisms `θ ∈ Aus(Q, *)`
with parastrophe permutation `σ` and trivial `u.fixedIdx`-th component. -/
def sigmaANucleus (q : Quasigroup Q) (σ : Perm3) (u : NucleusKind) : Set (Isostrophism Q) :=
  {θ | θ ∈ autostrophySubgroup q ∧ θ.perm = σ ∧ θ.triple u.fixedIdx = 1}

theorem sigmaANucleus_def (q : Quasigroup Q) (σ : Perm3) (u : NucleusKind) :
    sigmaANucleus q σ u =
      {θ | θ ∈ autostrophySubgroup q ∧ θ.perm = σ ∧ θ.triple u.fixedIdx = 1} := (rfl)

@[simp] theorem mem_sigmaANucleus_iff (q : Quasigroup Q) (σ : Perm3) (u : NucleusKind)
    (θ : Isostrophism Q) :
    θ ∈ sigmaANucleus q σ u ↔
      θ ∈ autostrophySubgroup q ∧ θ.perm = σ ∧ θ.triple u.fixedIdx = 1 := Iff.rfl

/-- The `i`-th component set $\prescript{\sigma}{i} N_u^A$ of the `u`-type $\sigma$-A-nucleus
(line 279), indexed by `i : Fin 3` (`0, 1, 2` for 1st, 2nd, 3rd components). -/
def sigmaANucleusComp (q : Quasigroup Q) (σ : Perm3) (u : NucleusKind) (i : Fin 3) :
    Set (RPerm Q) :=
  (fun θ : Isostrophism Q ↦ θ.triple i) '' sigmaANucleus q σ u

theorem sigmaANucleusComp_def (q : Quasigroup Q) (σ : Perm3) (u : NucleusKind) (i : Fin 3) :
    sigmaANucleusComp q σ u i =
      (fun θ : Isostrophism Q ↦ θ.triple i) '' sigmaANucleus q σ u := (rfl)

@[simp] theorem mem_sigmaANucleusComp_iff (q : Quasigroup Q) (σ : Perm3) (u : NucleusKind)
    (i : Fin 3) (f : RPerm Q) :
    f ∈ sigmaANucleusComp q σ u i ↔ ∃ θ ∈ sigmaANucleus q σ u, θ.triple i = f := Iff.rfl

/-- At $\sigma = \varepsilon$, the $\varepsilon$-A-nucleus $\prescript{\varepsilon}{} N_u^A$ is a
subgroup of `Isostrophism Q` (coinciding with the classical A-nucleus $N_u^A$, Definition 6 and
line 275). -/
def aNucleusSubgroup (q : Quasigroup Q) (u : NucleusKind) : Subgroup (Isostrophism Q) where
  carrier := sigmaANucleus q 1 u
  one_mem' := ⟨(autostrophySubgroup q).one_mem, rfl, rfl⟩
  mul_mem' {θ₁ θ₂} h₁ h₂ := by
    refine ⟨(autostrophySubgroup q).mul_mem h₁.1 h₂.1, ?_, ?_⟩
    · simp only [Isostrophism.mul_perm, h₁.2.1, h₂.2.1, mul_one]
    · simp only [Isostrophism.mul_triple, h₂.2.1, inv_one, MulOpposite.unop_one,
        Equiv.Perm.coe_one, id_eq, h₁.2.2, h₂.2.2, mul_one]
  inv_mem' {θ} h := by
    refine ⟨(autostrophySubgroup q).inv_mem h.1, ?_, ?_⟩
    · simp only [Isostrophism.inv_perm, h.2.1, inv_one]
    · simp only [Isostrophism.inv_triple, h.2.1, MulOpposite.unop_one, Equiv.Perm.coe_one, id_eq,
        h.2.2, inv_one]

@[simp] theorem coe_aNucleusSubgroup (q : Quasigroup Q) (u : NucleusKind) :
    (aNucleusSubgroup q u : Set (Isostrophism Q)) = sigmaANucleus q 1 u := (rfl)

/-- At $\sigma = \varepsilon$, each component set $\prescript{\varepsilon}{i} N_u^A$ is a subgroup
of `RPerm Q` (Definition 6, lines 228–237). -/
def aNucleusCompSubgroup (q : Quasigroup Q) (u : NucleusKind) (i : Fin 3) : Subgroup (RPerm Q) where
  carrier := sigmaANucleusComp q 1 u i
  one_mem' := ⟨1, (aNucleusSubgroup q u).one_mem, rfl⟩
  mul_mem' {f g} hf hg := by
    obtain ⟨θ₁, h₁, rfl⟩ := hf
    obtain ⟨θ₂, h₂, rfl⟩ := hg
    refine ⟨θ₁ * θ₂, (aNucleusSubgroup q u).mul_mem h₁ h₂, ?_⟩
    simp only [Isostrophism.mul_triple, h₂.2.1, inv_one, MulOpposite.unop_one, Equiv.Perm.coe_one,
      id_eq]
  inv_mem' {f} hf := by
    obtain ⟨θ, h, rfl⟩ := hf
    refine ⟨θ⁻¹, (aNucleusSubgroup q u).inv_mem h, ?_⟩
    simp only [Isostrophism.inv_triple, h.2.1, MulOpposite.unop_one, Equiv.Perm.coe_one, id_eq]

@[simp] theorem coe_aNucleusCompSubgroup (q : Quasigroup Q) (u : NucleusKind) (i : Fin 3) :
    (aNucleusCompSubgroup q u i : Set (RPerm Q)) = sigmaANucleusComp q 1 u i := (rfl)

/-- Trivial component set (line 281): when $\prescript{\sigma}{} N_u^A$ is nonempty, its
`u.fixedIdx`-th component set is `{1}`. -/
theorem sigmaANucleusComp_fixedIdx_of_nonempty (q : Quasigroup Q) (σ : Perm3) (u : NucleusKind)
    (hne : (sigmaANucleus q σ u).Nonempty) :
    sigmaANucleusComp q σ u u.fixedIdx = {1} := by
  ext f
  simp only [mem_sigmaANucleusComp_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨θ, hθ, rfl⟩
    exact hθ.2.2
  · rintro rfl
    obtain ⟨θ, hθ⟩ := hne
    exact ⟨θ, hθ, hθ.2.2⟩

/-- When $\prescript{\sigma}{} N_u^A$ is empty, every component set is empty. -/
theorem sigmaANucleusComp_eq_empty_of_empty (q : Quasigroup Q) (σ : Perm3) (u : NucleusKind)
    (i : Fin 3) (he : sigmaANucleus q σ u = ∅) :
    sigmaANucleusComp q σ u i = ∅ := by
  simp only [sigmaANucleusComp_def, he, Set.image_empty]

/-- Remark 1 (lines 284–294), repaired membership equivalence for all nucleus kinds:
`θ ∈ sigmaANucleus q σ u` iff `θ⁻¹ ∈ sigmaANucleus q σ⁻¹ (ofFixedIdx (σ⁻¹.unop u.fixedIdx))`.
Explicitly, for `θ = (σ, R)`, its inverse is `(σ⁻¹, fun i ↦ (R (σ.unop i))⁻¹)`. -/
theorem mem_sigmaANucleus_inv_iff (q : Quasigroup Q) (σ : Perm3) (u : NucleusKind)
    (θ : Isostrophism Q) :
    θ ∈ sigmaANucleus q σ u ↔
      θ⁻¹ ∈ sigmaANucleus q σ⁻¹ (NucleusKind.ofFixedIdx (σ⁻¹.unop u.fixedIdx)) := by
  simp only [mem_sigmaANucleus_iff, Isostrophism.inv_perm, Isostrophism.inv_triple,
    NucleusKind.fixedIdx_ofFixedIdx, Subgroup.inv_mem_iff]
  constructor
  · rintro ⟨hmem, rfl, hfix⟩
    refine ⟨hmem, rfl, ?_⟩
    simp only [perm3_unop_inv_apply, hfix, inv_one]
  · rintro ⟨hmem, hperm, hfix⟩
    have hσ : θ.perm = σ := inv_injective hperm
    refine ⟨hmem, hσ, ?_⟩
    rw [hσ, perm3_unop_inv_apply, inv_eq_one] at hfix
    exact hfix

/-- Remark 1 (lines 285–290), left-nucleus specialization with explicit triple
`θ = (σ, R)` and inverse `(σ⁻¹, fun i ↦ (R (σ.unop i))⁻¹)`. -/
theorem mem_left_sigmaANucleus_inv_iff (q : Quasigroup Q) (σ : Perm3) (R : Fin 3 → RPerm Q) :
    (⟨σ, R⟩ : Isostrophism Q) ∈ sigmaANucleus q σ .left ↔
      (⟨σ⁻¹, fun i ↦ (R (σ.unop i))⁻¹⟩ : Isostrophism Q) ∈
        sigmaANucleus q σ⁻¹ (NucleusKind.ofFixedIdx (σ⁻¹.unop 1)) := by
  simpa only [NucleusKind.fixedIdx_left, Isostrophism.inv_mk] using
    mem_sigmaANucleus_inv_iff q σ .left ⟨σ, R⟩

/-- Remark 1 (equation (5), line 292):
$\prescript{\sigma}{} N_u^A \neq \emptyset \iff \prescript{\sigma^{-1}}{} N_v^A \neq \emptyset$,
where $v = \mathrm{ofFixedIdx}(\sigma^{-1}(u.\mathrm{fixedIdx}))$. -/
theorem sigmaANucleus_nonempty_iff_inv (q : Quasigroup Q) (σ : Perm3) (u : NucleusKind) :
    (sigmaANucleus q σ u).Nonempty ↔
      (sigmaANucleus q σ⁻¹ (NucleusKind.ofFixedIdx (σ⁻¹.unop u.fixedIdx))).Nonempty := by
  constructor
  · rintro ⟨θ, hθ⟩
    exact ⟨θ⁻¹, (mem_sigmaANucleus_inv_iff q σ u θ).mp hθ⟩
  · rintro ⟨φ, hφ⟩
    refine ⟨φ⁻¹, ?_⟩
    have := (mem_sigmaANucleus_inv_iff q σ u φ⁻¹).mpr (by simpa only [inv_inv] using hφ)
    exact this

end SigmaANucleus

end Papers.arxiv_2205_00234

end
