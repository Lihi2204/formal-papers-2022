module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xavier Caruso, Agnès David, Ariane Mézard,
   "Can we dream of a 1-adic Langlands correspondence?", arXiv:2204.00658 (v1),
   https://arxiv.org/abs/2204.00658. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Topology.Algebra.Group.Profinite.ZHat.Ring

import Mathlib.Tactic.TypeStar

/-!
# Galois Theory over $\mathbb{Q}_1$

This module formalizes Appendix A.3 (`app:q1-galois`, lines 1343--1393) of Xavier Caruso,
Agnès David, and Ariane Mézard, *Can we dream of a 1-adic Langlands correspondence?*
(`arXiv:2204.00658v1`), proved under standard Lean axioms. For bare-centralizer and
discrete-topology obstructions over $\mathbb{Q}_1^{\mathrm{ur}}$, see
`Papers.arxiv_2204_00658.Q1UnramifiedObstructions`; for tame Galois groups over
$\mathbb{Q}_{1^n}$ and $\mathbb{Q}_1$ and their profinite inverse limits, see
`Papers.arxiv_2204_00658.Q1TameGalois`.

## Main declarations

- `q1Uniformizer`, `q1RootGen`, `q1Norm`, `Z1Submonoid`, `Q1Submonoid`, `Q1RootSubmonoid`,
  `iSup_Q1RootSubmonoid`: $\mathbb{F}_1$-analytic algebras $\mathbb{Z}_1$, $\mathbb{Q}_1$,
  $\mathbb{Q}_1[\sqrt[e]{\varpi}]$, and $\mathbb{Q}_1[\sqrt[\infty]{\varpi}]$.
- `BareAutQ1UnramPow`, `bareAutQ1UnramPow_mulEquiv`, `infinite_bareAutQ1UnramPow`,
  `AutQ1UnramPow`, `autQ1UnramPow_mulEquiv`, `autQ1UnramPow_eq_zpowers`,
  `AutQ1UnramMax`, `autQ1UnramMax_mulEquiv`, `q1UnramGalois_nonvacuity`:
  unramified Galois groups over $\mathbb{Q}_{1^n}$ and $\mathbb{Q}_1^{\mathrm{ur}}$ together
  with an unconditional non-degenerate witness.

## Source correspondence

- `dream-arxiv.tex` (`arXiv:2204.00658v1`):
  Appendix A.3 (`app:q1-galois`, lines 1343--1393).

## Formalization notes

Documents and resolves the missing norm-preservation and profinite-continuity requirements for
unramified automorphisms of $\mathrm{aRes}(\mathbb{Q}_{1^n})$ and
$\mathrm{aRes}(\mathbb{Q}_1^{\mathrm{ur}})$; see `Papers/arxiv_2204_00658/README.md`
(`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2204_00658

universe u

/-! ### $\mathbb{F}_1$-analytic algebras $\mathbb{Z}_1$, $\mathbb{Q}_1$, and root towers -/

/-- The formal uniformizer $\varpi = \varpi^1$ inside $\varpi^{\mathbb{Q}}$. -/
def q1Uniformizer : Multiplicative ℚ := Multiplicative.ofAdd (1 : ℚ)

/-- Unfolding identity for `q1Uniformizer`. -/
theorem q1Uniformizer_def : q1Uniformizer = Multiplicative.ofAdd (1 : ℚ) := by rfl

/-- The formal $e$-th root $\sqrt[e]{\varpi} = \varpi^{1/e}$ inside $\varpi^{\mathbb{Q}}$. -/
def q1RootGen (e : ℕ) : Multiplicative ℚ := Multiplicative.ofAdd ((1 : ℚ) / e)

/-- Unfolding identity for `q1RootGen`. -/
theorem q1RootGen_def (e : ℕ) : q1RootGen e = Multiplicative.ofAdd ((1 : ℚ) / e) := by
  rfl

/-- Raising the formal $e$-th root $\sqrt[e]{\varpi}$ to the $e$-th power yields $\varpi$. -/
@[simp]
theorem q1RootGen_pow (e : ℕ) [NeZero e] : q1RootGen e ^ e = q1Uniformizer := by
  rw [q1RootGen_def, q1Uniformizer_def, ← ofAdd_nsmul, nsmul_eq_mul,
    mul_one_div_cancel (Nat.cast_ne_zero.mpr (NeZero.ne e))]

/-- The uniformizer norm $\|\varpi^v\| = r^v$ on $\varpi^{\mathbb{Q}}$. -/
noncomputable def q1Norm (r : ℝ) (v : Multiplicative ℚ) : ℝ := r ^ (v.toAdd : ℝ)

/-- Unfolding identity for `q1Norm`. -/
theorem q1Norm_def (r : ℝ) (v : Multiplicative ℚ) : q1Norm r v = r ^ (v.toAdd : ℝ) := by rfl

/-- The norm of $\varpi^0 = 1$ equals $1$. -/
@[simp]
theorem q1Norm_one (r : ℝ) : q1Norm r 1 = 1 := by simp [q1Norm_def]

/-- The uniformizer norm is multiplicative for positive base $r > 0$. -/
theorem q1Norm_mul {r : ℝ} (hr : 0 < r) (v w : Multiplicative ℚ) :
    q1Norm r (v * w) = q1Norm r v * q1Norm r w := by
  simp only [q1Norm_def, toAdd_mul, Rat.cast_add]; exact Real.rpow_add hr _ _

/-- For $0 < r < 1$, the map $v \mapsto \|\varpi^v\| = r^v$ is strictly antitone on
$\mathbb{Q}$. -/
theorem q1Norm_strictAnti {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    StrictAnti (fun v : ℚ ↦ q1Norm r (Multiplicative.ofAdd v)) := fun _ _ hab ↦ by
  simpa [q1Norm_def] using Real.rpow_lt_rpow_of_exponent_gt hr0 hr1 (Rat.cast_lt.mpr hab)

/-- For $0 < r < 1$, the uniformizer norm is injective on $\varpi^{\mathbb{Q}}$. -/
theorem q1Norm_injective {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) : Function.Injective (q1Norm r) :=
  fun _ _ h ↦ Multiplicative.toAdd.injective <|
    (q1Norm_strictAnti hr0 hr1).injective (by simpa [ofAdd_toAdd] using h)

/-- The submonoid $\varpi^{\mathbb{N}} \le \varpi^{\mathbb{Q}}$ underlying $\mathbb{Z}_1$. -/
def Z1Submonoid : Submonoid (Multiplicative ℚ) where
  carrier := { v | ∃ k : ℕ, v = Multiplicative.ofAdd (k : ℚ) }
  one_mem' := ⟨0, by simp⟩
  mul_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, by rw [Nat.cast_add, ofAdd_add]⟩

/-- Membership characterization for `Z1Submonoid`. -/
@[simp]
theorem mem_Z1Submonoid (v : Multiplicative ℚ) :
    v ∈ Z1Submonoid ↔ ∃ k : ℕ, v = Multiplicative.ofAdd (k : ℚ) := by rfl

/-- The submonoid $\varpi^{\mathbb{Z}} \le \varpi^{\mathbb{Q}}$ underlying $\mathbb{Q}_1$. -/
def Q1Submonoid : Submonoid (Multiplicative ℚ) where
  carrier := { v | ∃ k : ℤ, v = Multiplicative.ofAdd (k : ℚ) }
  one_mem' := ⟨0, by simp⟩
  mul_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, by rw [Int.cast_add, ofAdd_add]⟩

/-- Membership characterization for `Q1Submonoid`. -/
@[simp]
theorem mem_Q1Submonoid (v : Multiplicative ℚ) :
    v ∈ Q1Submonoid ↔ ∃ k : ℤ, v = Multiplicative.ofAdd (k : ℚ) := by rfl

/-- The submonoid $\varpi^{\frac{1}{e}\mathbb{Z}} \le \varpi^{\mathbb{Q}}$ underlying
$\mathbb{Q}_1[\sqrt[e]{\varpi}]$. -/
def Q1RootSubmonoid (e : ℕ) : Submonoid (Multiplicative ℚ) where
  carrier := { v | ∃ k : ℤ, v = Multiplicative.ofAdd ((k : ℚ) / e) }
  one_mem' := ⟨0, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, by rw [Int.cast_add, add_div, ofAdd_add]⟩

/-- Membership characterization for `Q1RootSubmonoid`. -/
@[simp]
theorem mem_Q1RootSubmonoid (e : ℕ) (v : Multiplicative ℚ) :
    v ∈ Q1RootSubmonoid e ↔ ∃ k : ℤ, v = Multiplicative.ofAdd ((k : ℚ) / e) := by rfl

/-- Inclusion $\varpi^{\mathbb{N}} \le \varpi^{\mathbb{Z}}$. -/
theorem Z1Submonoid_le_Q1Submonoid : Z1Submonoid ≤ Q1Submonoid := by
  rintro _ ⟨k, rfl⟩; exact ⟨(k : ℤ), by simp⟩

/-- Inclusion $\varpi^{\mathbb{Z}} \le \varpi^{\frac{1}{e}\mathbb{Z}}$. -/
theorem Q1Submonoid_le_Q1RootSubmonoid (e : ℕ) [NeZero e] : Q1Submonoid ≤ Q1RootSubmonoid e := by
  rintro _ ⟨k, rfl⟩
  exact ⟨k * e, by
    rw [Int.cast_mul, Int.cast_natCast,
      mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne e))]⟩

/-- Divisibility compatibility $\varpi^{\frac{1}{e_1}\mathbb{Z}} \le
\varpi^{\frac{1}{e_2}\mathbb{Z}}$ whenever $e_1 \mid e_2$. -/
theorem Q1RootSubmonoid_le_of_dvd {e₁ e₂ : ℕ} [NeZero e₂] (h : e₁ ∣ e₂) :
    Q1RootSubmonoid e₁ ≤ Q1RootSubmonoid e₂ := by
  rcases h with ⟨d, hd⟩
  have hd0 : d ≠ 0 := fun h0 ↦ NeZero.ne e₂ (by rw [hd, h0, mul_zero])
  rintro _ ⟨k, rfl⟩
  exact ⟨k * d, by
    rw [hd, Nat.cast_mul, Int.cast_mul, Int.cast_natCast,
      mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr hd0)]⟩

/-- The directed union of $\varpi^{\frac{1}{e}\mathbb{Z}}$ over $e \in \mathbb{N}_{>0}$ equals
the full monoid $\varpi^{\mathbb{Q}}$. -/
theorem iSup_Q1RootSubmonoid : (⨆ e : ℕ+, Q1RootSubmonoid (e : ℕ)) = ⊤ :=
  eq_top_iff.mpr fun v _ ↦ Submonoid.mem_iSup_of_mem ⟨v.toAdd.den, v.toAdd.pos⟩
    ⟨v.toAdd.num, by simp [Rat.num_div_den]⟩

/-! ### Unramified extensions $\mathbb{Q}_{1^n}$ and $\mathbb{Q}_1^{\mathrm{ur}}$ -/

/-- The uniformizer norm $\|\varpi^v\| = r^v$ on $\varpi^{\mathbb{Z}}$ via integer powers. -/
noncomputable def q1IntNorm (r : ℝ) (v : Multiplicative ℤ) : ℝ := r ^ v.toAdd

/-- Unfolding identity for `q1IntNorm`. -/
theorem q1IntNorm_def (r : ℝ) (v : Multiplicative ℤ) : q1IntNorm r v = r ^ v.toAdd := by rfl

/-- For $0 < r < 1$, the integer uniformizer norm is injective on $\varpi^{\mathbb{Z}}$. -/
theorem q1IntNorm_injective {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Function.Injective (q1IntNorm r) := fun _ _ h ↦
  Multiplicative.toAdd.injective <| (zpow_right_strictAnti₀ hr0 hr1).injective h

private def addFstHom {α β : Type*} [AddCommGroup α] :
    Multiplicative α →* Equiv.Perm (α × β) where
  toFun c :=
    { toFun := fun p ↦ (p.1 + c.toAdd, p.2), invFun := fun p ↦ (p.1 - c.toAdd, p.2),
      left_inv := fun _ ↦ by simp, right_inv := fun _ ↦ by simp }
  map_one' := Equiv.ext fun _ ↦ by simp
  map_mul' c₁ c₂ := Equiv.ext fun p ↦ Prod.ext
    (by change p.1 + (c₁.toAdd + c₂.toAdd) = p.1 + c₂.toAdd + c₁.toAdd; abel) rfl

private def mulSndHom {α : Type*} : Multiplicative ℤ →* Equiv.Perm (α × Multiplicative ℤ) where
  toFun v :=
    { toFun := fun p ↦ (p.1, v * p.2), invFun := fun p ↦ (p.1, v⁻¹ * p.2),
      left_inv := fun _ ↦ by simp, right_inv := fun _ ↦ by simp }
  map_one' := Equiv.ext fun _ ↦ by simp
  map_mul' _ _ := Equiv.ext fun _ ↦ Prod.ext rfl (by simp [mul_assoc])

private theorem apply_eq_of_commute_mulSnd {α : Type*} {f : Equiv.Perm (α × Multiplicative ℤ)}
    (hshift : Commute f (mulSndHom (Multiplicative.ofAdd 1))) (p : α × Multiplicative ℤ) :
    f p = ((f (p.1, 1)).1, p.2 * (f (p.1, 1)).2) := by
  have hcomm := congrArg (fun g : Equiv.Perm _ ↦ g (p.1, 1)) (hshift.zpow_right p.2.toAdd)
  have hpow : (mulSndHom (α := α) (Multiplicative.ofAdd 1)) ^ p.2.toAdd = mulSndHom p.2 := by
    rw [← map_zpow]; congr 1; exact Multiplicative.toAdd.injective (by simp)
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hpow] at hcomm
  simpa [mulSndHom] using hcomm

private theorem fst_eq_of_commute_mulSnd {α : Type*} {f : Equiv.Perm (α × Multiplicative ℤ)}
    (hshift : Commute f (mulSndHom (Multiplicative.ofAdd 1))) (p : α × Multiplicative ℤ) :
    (f p).1 = (f (p.1, 1)).1 :=
  (congrArg Prod.fst (apply_eq_of_commute_mulSnd hshift p)).trans rfl

/-- Frobenius shift $(i, v) \mapsto (i + 1, v)$ on $\mathbb{Z}/n\mathbb{Z} \times
\varpi^{\mathbb{Z}}$. -/
def q1UnramPowFrob (n : ℕ) : Equiv.Perm (ZMod n × Multiplicative ℤ) :=
  addFstHom (Multiplicative.ofAdd (1 : ZMod n))

/-- Evaluation of `q1UnramPowFrob`. -/
@[simp]
theorem q1UnramPowFrob_apply (n : ℕ) (p : ZMod n × Multiplicative ℤ) :
    q1UnramPowFrob n p = (p.1 + 1, p.2) := by rfl

/-- Multiplication by $\varpi$ on $\mathbb{Z}/n\mathbb{Z} \times \varpi^{\mathbb{Z}}$. -/
def q1UnramPowShift (n : ℕ) : Equiv.Perm (ZMod n × Multiplicative ℤ) :=
  mulSndHom (Multiplicative.ofAdd 1)

/-- Evaluation of `q1UnramPowShift`. -/
@[simp]
theorem q1UnramPowShift_apply (n : ℕ) (p : ZMod n × Multiplicative ℤ) :
    q1UnramPowShift n p = (p.1, Multiplicative.ofAdd 1 * p.2) := by rfl

/-- Bare centralizer of the Frobenius shift and $\varpi$-multiplication inside
$\mathrm{Sym}(\mathbb{Z}/n\mathbb{Z} \times \varpi^{\mathbb{Z}})$, omitting norm preservation. -/
def BareAutQ1UnramPow (n : ℕ) :
    Subgroup (Equiv.Perm (ZMod n × Multiplicative ℤ)) where
  carrier := { f | Commute f (q1UnramPowFrob n) ∧ Commute f (q1UnramPowShift n) }
  one_mem' := ⟨Commute.one_left _, Commute.one_left _⟩
  mul_mem' := fun ⟨hf1, hf2⟩ ⟨hg1, hg2⟩ ↦ ⟨hf1.mul_left hg1, hf2.mul_left hg2⟩
  inv_mem' := fun ⟨hf1, hf2⟩ ↦ ⟨hf1.inv_left, hf2.inv_left⟩

/-- Membership characterization for `BareAutQ1UnramPow`. -/
@[simp]
theorem mem_BareAutQ1UnramPow (n : ℕ)
    (f : Equiv.Perm (ZMod n × Multiplicative ℤ)) :
    f ∈ BareAutQ1UnramPow n ↔
      Commute f (q1UnramPowFrob n) ∧ Commute f (q1UnramPowShift n) := by rfl

/-- Multiplication by $\varpi$ belongs to the bare centralizer `BareAutQ1UnramPow n`. -/
theorem q1UnramPowShift_mem_BareAutQ1UnramPow (n : ℕ) :
    q1UnramPowShift n ∈ BareAutQ1UnramPow n :=
  ⟨Equiv.ext fun _ ↦ rfl, Commute.refl _⟩

private theorem bareAutQ1UnramPow_eq (n : ℕ) [NeZero n]
    {f : Equiv.Perm (ZMod n × Multiplicative ℤ)} (hf : f ∈ BareAutQ1UnramPow n)
    (p : ZMod n × Multiplicative ℤ) : f p = (p.1 + (f (0, 1)).1, p.2 * (f (0, 1)).2) := by
  rcases hf with ⟨hfrob, hshift⟩
  have hfrob_k := congrArg (fun g : Equiv.Perm _ ↦ g (0, 1)) (hfrob.pow_right p.1.val)
  have hpowf : q1UnramPowFrob n ^ p.1.val = addFstHom (Multiplicative.ofAdd p.1) := by
    rw [q1UnramPowFrob, ← map_pow]; congr 1
    exact Multiplicative.toAdd.injective (by simp [nsmul_eq_mul])
  simp only [Equiv.Perm.mul_apply, hpowf, addFstHom, MonoidHom.coe_mk, OneHom.coe_mk,
    Equiv.coe_fn_mk, zero_add, toAdd_ofAdd] at hfrob_k
  rw [apply_eq_of_commute_mulSnd hshift p, hfrob_k, add_comm]

/-- Without norm preservation, the bare centralizer of Frobenius and $\varpi$-multiplication is
isomorphic to $\mathbb{Z}/n\mathbb{Z} \times \mathbb{Z}$. -/
def bareAutQ1UnramPow_mulEquiv (n : ℕ) [NeZero n] :
    BareAutQ1UnramPow n ≃* Multiplicative (ZMod n) × Multiplicative ℤ where
  toFun f := (Multiplicative.ofAdd (f.1 (0, 1)).1, (f.1 (0, 1)).2)
  invFun cv :=
    ⟨{ toFun := fun p ↦ (p.1 + cv.1.toAdd, p.2 * cv.2)
       invFun := fun p ↦ (p.1 - cv.1.toAdd, p.2 * cv.2⁻¹)
       left_inv := fun _ ↦ Prod.ext (by simp) (by simp [mul_assoc])
       right_inv := fun _ ↦ Prod.ext (by simp) (by simp [mul_assoc]) },
     ⟨Equiv.ext fun p ↦ Prod.ext (add_right_comm p.1 1 cv.1.toAdd) rfl,
      Equiv.ext fun p ↦ Prod.ext rfl (by
        change (Multiplicative.ofAdd 1 * p.2) * cv.2 = Multiplicative.ofAdd 1 * (p.2 * cv.2)
        exact mul_assoc _ _ _)⟩⟩
  left_inv f := Subtype.ext <| Equiv.ext fun p ↦ (bareAutQ1UnramPow_eq n f.2 p).symm
  right_inv _ := Prod.ext (by simp) (by simp)
  map_mul' f g := by
    have hf := bareAutQ1UnramPow_eq n f.2 (g.1 (0, 1))
    refine Prod.ext ?_ ?_
    · change Multiplicative.ofAdd (f.1 (g.1 (0, 1))).1 =
        Multiplicative.ofAdd (f.1 (0, 1)).1 * Multiplicative.ofAdd (g.1 (0, 1)).1
      rw [hf, add_comm, ofAdd_add]
    · change (f.1 (g.1 (0, 1))).2 = (f.1 (0, 1)).2 * (g.1 (0, 1)).2
      rw [hf, mul_comm]

/-- The bare centralizer `BareAutQ1UnramPow n` is infinite for $n > 0$. -/
theorem infinite_bareAutQ1UnramPow (n : ℕ) [NeZero n] :
    Infinite (BareAutQ1UnramPow n) :=
  Infinite.of_injective
    (fun k : ℤ ↦ (bareAutQ1UnramPow_mulEquiv n).symm (1, Multiplicative.ofAdd k))
    fun _ _ h ↦ Multiplicative.ofAdd.injective <|
      congrArg Prod.snd ((bareAutQ1UnramPow_mulEquiv n).symm.injective h)

/-- Automorphism group of $\mathrm{aRes}_{\mathbb{F}_{1^n}/\mathbb{F}_1}(\mathbb{Q}_{1^n})$:
bijections commuting with Frobenius and $\varpi$-multiplication and preserving $\|\varpi^v\|$. -/
def AutQ1UnramPow (n : ℕ) (r : ℝ) :
    Subgroup (Equiv.Perm (ZMod n × Multiplicative ℤ)) where
  carrier := { f | Commute f (q1UnramPowFrob n) ∧ Commute f (q1UnramPowShift n) ∧
    ∀ p, q1IntNorm r (f p).2 = q1IntNorm r p.2 }
  one_mem' := ⟨Commute.one_left _, Commute.one_left _, fun _ ↦ rfl⟩
  mul_mem' := fun ⟨hf1, hf2, hf3⟩ ⟨hg1, hg2, hg3⟩ ↦
    ⟨hf1.mul_left hg1, hf2.mul_left hg2, fun p ↦ (hf3 _).trans (hg3 p)⟩
  inv_mem' := fun {f} ⟨hf1, hf2, hf3⟩ ↦
    ⟨hf1.inv_left, hf2.inv_left, fun p ↦ by simpa using (hf3 (f⁻¹ p)).symm⟩

/-- Membership characterization for `AutQ1UnramPow`. -/
@[simp]
theorem mem_AutQ1UnramPow (n : ℕ) (r : ℝ)
    (f : Equiv.Perm (ZMod n × Multiplicative ℤ)) :
    f ∈ AutQ1UnramPow n r ↔ Commute f (q1UnramPowFrob n) ∧ Commute f (q1UnramPowShift n) ∧
      ∀ p, q1IntNorm r (f p).2 = q1IntNorm r p.2 := by rfl

/-- For $0 < r < 1$, preserving the uniformizer norm is equivalent to stabilizing the unit fiber
$\mathbb{Z}/n\mathbb{Z} \times \{1\}$ in the second coordinate. -/
theorem mem_AutQ1UnramPow_iff_fixes_unit_fiber (n : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (f : Equiv.Perm (ZMod n × Multiplicative ℤ)) :
    f ∈ AutQ1UnramPow n r ↔ Commute f (q1UnramPowFrob n) ∧ Commute f (q1UnramPowShift n) ∧
      ∀ i : ZMod n, (f (i, 1)).2 = 1 :=
  ⟨fun ⟨hf1, hf2, hf3⟩ ↦ ⟨hf1, hf2, fun i ↦ q1IntNorm_injective hr0 hr1 (hf3 (i, 1))⟩,
   fun ⟨hf1, hf2, hf3⟩ ↦ ⟨hf1, hf2, fun p ↦ by
     rw [congrArg Prod.snd (apply_eq_of_commute_mulSnd hf2 p), hf3 p.1, mul_one]⟩⟩

/-- Frobenius shift belongs to `AutQ1UnramPow n r`. -/
theorem q1UnramPowFrob_mem_AutQ1UnramPow (n : ℕ) (r : ℝ) :
    q1UnramPowFrob n ∈ AutQ1UnramPow n r := ⟨Commute.refl _, Equiv.ext fun _ ↦ rfl, fun _ ↦ rfl⟩

private theorem autQ1UnramPow_eq_trans (n : ℕ) [NeZero n] {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {f : Equiv.Perm (ZMod n × Multiplicative ℤ)} (hf : f ∈ AutQ1UnramPow n r)
    (p : ZMod n × Multiplicative ℤ) : f p = (p.1 + (f (0, 1)).1, p.2) := by
  rcases hf with ⟨hfrob, hshift, hnorm⟩
  have h0 : f (0, p.2) = ((f (0, 1)).1, p.2) :=
    Prod.ext (fst_eq_of_commute_mulSnd hshift (0, p.2)) (q1IntNorm_injective hr0 hr1 (hnorm _))
  have hfrob_k := congrArg (fun g : Equiv.Perm _ ↦ g (0, p.2)) (hfrob.pow_right p.1.val)
  have hpowf : q1UnramPowFrob n ^ p.1.val = addFstHom (Multiplicative.ofAdd p.1) := by
    rw [q1UnramPowFrob, ← map_pow]; congr 1
    exact Multiplicative.toAdd.injective (by simp [nsmul_eq_mul])
  simp only [Equiv.Perm.mul_apply, hpowf, addFstHom, MonoidHom.coe_mk, OneHom.coe_mk,
    Equiv.coe_fn_mk, zero_add, toAdd_ofAdd, h0] at hfrob_k
  rw [hfrob_k, add_comm]

/-- Canonical isomorphism $\mathrm{Aut}_{\varphi, \varpi}(\mathrm{aRes}_{\mathbb{F}_{1^n}/
\mathbb{F}_1}(\mathbb{Q}_{1^n})) \simeq \mathbb{Z}/n\mathbb{Z}$ for $0 < r < 1$. -/
def autQ1UnramPow_mulEquiv (n : ℕ) [NeZero n] {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    AutQ1UnramPow n r ≃* Multiplicative (ZMod n) where
  toFun f := Multiplicative.ofAdd (f.1 (0, 1)).1
  invFun c := ⟨addFstHom c, ⟨Equiv.ext fun p ↦ Prod.ext (add_right_comm p.1 1 c.toAdd) rfl,
    Equiv.ext fun _ ↦ rfl, fun _ ↦ rfl⟩⟩
  left_inv f := Subtype.ext <| Equiv.ext fun p ↦ (autQ1UnramPow_eq_trans n hr0 hr1 f.2 p).symm
  right_inv _ := by simp [addFstHom]
  map_mul' f g := by
    have hf := autQ1UnramPow_eq_trans n hr0 hr1 f.2 (g.1 (0, 1))
    rw [show ((f * g).1 (0, 1)).1 = (f.1 (0, 1)).1 + (g.1 (0, 1)).1 from by
      change (f.1 (g.1 (0, 1))).1 = _; rw [hf, add_comm], ofAdd_add]

/-- `autQ1UnramPow_mulEquiv` sends the Frobenius shift to $1 \in \mathbb{Z}/n\mathbb{Z}$. -/
@[simp]
theorem autQ1UnramPow_mulEquiv_frob (n : ℕ) [NeZero n] {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    autQ1UnramPow_mulEquiv n hr0 hr1 ⟨q1UnramPowFrob n, q1UnramPowFrob_mem_AutQ1UnramPow n r⟩ =
      Multiplicative.ofAdd 1 := by simp [autQ1UnramPow_mulEquiv]

/-- `AutQ1UnramPow n r` is cyclic, generated by the Frobenius shift for $0 < r < 1$. -/
theorem autQ1UnramPow_eq_zpowers (n : ℕ) [NeZero n] {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    AutQ1UnramPow n r = Subgroup.zpowers (q1UnramPowFrob n) := by
  refine le_antisymm ?_ (Subgroup.zpowers_le.mpr (q1UnramPowFrob_mem_AutQ1UnramPow n r))
  intro f hf; refine ⟨((f (0, 1)).1.val : ℤ), Equiv.ext fun p ↦ ?_⟩
  change (q1UnramPowFrob n ^ ((f (0, 1)).1.val : ℤ)) p = f p
  rw [zpow_natCast, q1UnramPowFrob, ← map_pow,
    show Multiplicative.ofAdd (1 : ZMod n) ^ (f (0, 1)).1.val = Multiplicative.ofAdd (f (0, 1)).1
      from Multiplicative.toAdd.injective (by simp [nsmul_eq_mul]),
    autQ1UnramPow_eq_trans n hr0 hr1 hf p]; rfl

/-- Frobenius shift $(a, v) \mapsto (a + 1, v)$ on $\hat{\mathbb{Z}} \times
\varpi^{\mathbb{Z}}$. -/
noncomputable def q1UnramMaxFrob :
    Equiv.Perm (Additive TauCeti.zHat.{u} × Multiplicative ℤ) :=
  addFstHom (Multiplicative.ofAdd (1 : Additive TauCeti.zHat.{u}))

/-- Evaluation of `q1UnramMaxFrob`. -/
@[simp]
theorem q1UnramMaxFrob_apply (p : Additive TauCeti.zHat.{u} × Multiplicative ℤ) :
    q1UnramMaxFrob p = (p.1 + 1, p.2) := by rfl

/-- Multiplication by $\varpi$ on $\hat{\mathbb{Z}} \times \varpi^{\mathbb{Z}}$. -/
def q1UnramMaxShift : Equiv.Perm (Additive TauCeti.zHat.{u} × Multiplicative ℤ) :=
  mulSndHom (Multiplicative.ofAdd 1)

/-- Evaluation of `q1UnramMaxShift`. -/
@[simp]
theorem q1UnramMaxShift_apply (p : Additive TauCeti.zHat.{u} × Multiplicative ℤ) :
    q1UnramMaxShift p = (p.1, Multiplicative.ofAdd 1 * p.2) := by rfl

/-- Automorphism group of $\mathrm{aRes}_{\overline{\mathbb{F}}_1/\mathbb{F}_1}
(\mathbb{Q}_1^{\mathrm{ur}})$: homeomorphisms of $\hat{\mathbb{Z}} \times \varpi^{\mathbb{Z}}$
commuting with Frobenius and $\varpi$-multiplication and preserving $\|\varpi^v\|$. -/
noncomputable def AutQ1UnramMax (r : ℝ) :
    Subgroup (Equiv.Perm (Additive TauCeti.zHat.{u} × Multiplicative ℤ)) where
  carrier := { f | Commute f q1UnramMaxFrob.{u} ∧ Commute f q1UnramMaxShift.{u} ∧
    (∀ p, q1IntNorm r (f p).2 = q1IntNorm r p.2) ∧ Continuous f ∧ Continuous f.symm }
  one_mem' := ⟨Commute.one_left _, Commute.one_left _, fun _ ↦ rfl, continuous_id, continuous_id⟩
  mul_mem' := fun ⟨hf1, hf2, hf3, hf4, hf5⟩ ⟨hg1, hg2, hg3, hg4, hg5⟩ ↦
    ⟨hf1.mul_left hg1, hf2.mul_left hg2, fun p ↦ (hf3 _).trans (hg3 p),
      hf4.comp hg4, hg5.comp hf5⟩
  inv_mem' := fun {f} ⟨hf1, hf2, hf3, hf4, hf5⟩ ↦
    ⟨hf1.inv_left, hf2.inv_left, fun p ↦ by simpa using (hf3 (f⁻¹ p)).symm, hf5, hf4⟩

/-- Membership characterization for `AutQ1UnramMax`. -/
@[simp]
theorem mem_AutQ1UnramMax (r : ℝ)
    (f : Equiv.Perm (Additive TauCeti.zHat.{u} × Multiplicative ℤ)) :
    f ∈ AutQ1UnramMax.{u} r ↔ Commute f q1UnramMaxFrob.{u} ∧ Commute f q1UnramMaxShift.{u} ∧
      (∀ p, q1IntNorm r (f p).2 = q1IntNorm r p.2) ∧ Continuous f ∧ Continuous f.symm := by rfl

/-- For $0 < r < 1$, preserving the uniformizer norm in `AutQ1UnramMax r` is equivalent to
stabilizing the unit fiber $\hat{\mathbb{Z}} \times \{1\}$ in the second coordinate. -/
theorem mem_AutQ1UnramMax_iff_fixes_unit_fiber {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (f : Equiv.Perm (Additive TauCeti.zHat.{u} × Multiplicative ℤ)) :
    f ∈ AutQ1UnramMax.{u} r ↔ Commute f q1UnramMaxFrob ∧ Commute f q1UnramMaxShift ∧
      (∀ a, (f (a, 1)).2 = 1) ∧ Continuous f ∧ Continuous f.symm :=
  ⟨fun ⟨hf1, hf2, hf3, hf4, hf5⟩ ↦
    ⟨hf1, hf2, fun a ↦ q1IntNorm_injective hr0 hr1 (hf3 (a, 1)), hf4, hf5⟩,
   fun ⟨hf1, hf2, hf3, hf4, hf5⟩ ↦ ⟨hf1, hf2, fun p ↦ by
     rw [congrArg Prod.snd (apply_eq_of_commute_mulSnd hf2 p), hf3 p.1, mul_one], hf4, hf5⟩⟩

private theorem addFstHom_mem_AutQ1UnramMax (r : ℝ) (c : Additive TauCeti.zHat.{u}) :
    addFstHom (Multiplicative.ofAdd c) ∈ AutQ1UnramMax.{u} r :=
  ⟨Equiv.ext fun p ↦ Prod.ext (add_right_comm p.1 1 c) rfl, Equiv.ext fun _ ↦ rfl, fun _ ↦ rfl,
    (continuous_fst.add continuous_const).prodMk continuous_snd,
    (continuous_fst.sub continuous_const).prodMk continuous_snd⟩

/-- Frobenius shift belongs to `AutQ1UnramMax r`. -/
theorem q1UnramMaxFrob_mem_AutQ1UnramMax (r : ℝ) : q1UnramMaxFrob.{u} ∈ AutQ1UnramMax.{u} r :=
  addFstHom_mem_AutQ1UnramMax r 1

private theorem q1UnramMax_apply_int_one
    {f : Equiv.Perm (Additive TauCeti.zHat.{u} × Multiplicative ℤ)}
    (hfrob : Commute f q1UnramMaxFrob.{u}) (k : ℤ) :
    f ((k : Additive TauCeti.zHat.{u}), 1) =
      ((k : Additive TauCeti.zHat.{u}) + (f (0, 1)).1, (f (0, 1)).2) := by
  have hcomm := congrArg (fun g : Equiv.Perm _ ↦ g (0, 1)) (hfrob.zpow_right k)
  have hpow : q1UnramMaxFrob.{u} ^ k =
      addFstHom (Multiplicative.ofAdd (k : Additive TauCeti.zHat.{u})) := by
    rw [q1UnramMaxFrob, ← map_zpow]; congr 1
  simp only [Equiv.Perm.mul_apply, hpow, addFstHom, MonoidHom.coe_mk, OneHom.coe_mk,
    Equiv.coe_fn_mk, zero_add, toAdd_ofAdd] at hcomm
  rw [hcomm, add_comm]

private theorem autQ1UnramMax_eq_trans_of_cont {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {f : Equiv.Perm (Additive TauCeti.zHat.{u} × Multiplicative ℤ)}
    (hfrob : Commute f q1UnramMaxFrob.{u}) (hshift : Commute f q1UnramMaxShift.{u})
    (hnorm : ∀ p, q1IntNorm r (f p).2 = q1IntNorm r p.2)
    (hcont : Continuous fun a : Additive TauCeti.zHat.{u} ↦ (f (a, 1)).1)
    (p : Additive TauCeti.zHat.{u} × Multiplicative ℤ) : f p = (p.1 + (f (0, 1)).1, p.2) := by
  have h_eq := TauCeti.zHat.denseRange_intCast.equalizer (continuous_toMul.comp hcont)
    (continuous_toMul.comp (continuous_id.add continuous_const))
    (funext fun k ↦ congrArg (fun q ↦ Additive.toMul q.1) (q1UnramMax_apply_int_one hfrob k))
  refine Prod.ext ?_ (q1IntNorm_injective hr0 hr1 (hnorm p))
  rw [fst_eq_of_commute_mulSnd hshift p]
  exact Additive.toMul.injective (congrFun h_eq p.1)

/-- For $0 < r < 1$, continuity in the first coordinate at $v = 1$ characterizes membership in
`AutQ1UnramMax r`. -/
theorem mem_AutQ1UnramMax_iff_continuous_fst {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (f : Equiv.Perm (Additive TauCeti.zHat.{u} × Multiplicative ℤ)) :
    f ∈ AutQ1UnramMax.{u} r ↔ Commute f q1UnramMaxFrob.{u} ∧ Commute f q1UnramMaxShift.{u} ∧
      (∀ p, q1IntNorm r (f p).2 = q1IntNorm r p.2) ∧
      Continuous (fun a : Additive TauCeti.zHat.{u} ↦ (f (a, 1)).1) :=
  ⟨fun ⟨h1, h2, h3, h4, _⟩ ↦
      ⟨h1, h2, h3, continuous_fst.comp (h4.comp (continuous_id.prodMk continuous_const))⟩,
   fun ⟨h1, h2, h3, h4⟩ ↦ by
     have hf : f = addFstHom (Multiplicative.ofAdd (f (0, 1)).1) :=
       Equiv.ext fun p ↦ autQ1UnramMax_eq_trans_of_cont hr0 hr1 h1 h2 h3 h4 p
     rw [hf]; exact addFstHom_mem_AutQ1UnramMax r _⟩

/-- Canonical isomorphism $\mathrm{Aut}_{\varphi, \varpi}^{\mathrm{cont}}
(\mathrm{aRes}_{\overline{\mathbb{F}}_1/\mathbb{F}_1}(\mathbb{Q}_1^{\mathrm{ur}})) \simeq
\hat{\mathbb{Z}}$ for $0 < r < 1$. -/
noncomputable def autQ1UnramMax_mulEquiv {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    AutQ1UnramMax.{u} r ≃* TauCeti.zHat.{u} where
  toFun f := Additive.toMul (f.1 (0, 1)).1
  invFun x := ⟨addFstHom (Multiplicative.ofAdd (Additive.ofMul x)),
    addFstHom_mem_AutQ1UnramMax r (Additive.ofMul x)⟩
  left_inv f := by
    obtain ⟨h1, h2, h3, h4, _⟩ := f.2
    exact Subtype.ext <| Equiv.ext fun p ↦ (autQ1UnramMax_eq_trans_of_cont hr0 hr1 h1 h2 h3
      (continuous_fst.comp (h4.comp (continuous_id.prodMk continuous_const))) p).symm
  right_inv _ := by simp [addFstHom]
  map_mul' f g := by
    obtain ⟨hf1, hf2, hf3, hf4, _⟩ := f.2
    have hf := autQ1UnramMax_eq_trans_of_cont hr0 hr1 hf1 hf2 hf3
      (continuous_fst.comp (hf4.comp (continuous_id.prodMk continuous_const))) (g.1 (0, 1))
    rw [show ((f * g).1 (0, 1)).1 = (f.1 (0, 1)).1 + (g.1 (0, 1)).1 from by
      change (f.1 (g.1 (0, 1))).1 = _; rw [hf, add_comm], toMul_add]

/-- `autQ1UnramMax_mulEquiv` sends the Frobenius shift to `TauCeti.zHat.gen`. -/
@[simp]
theorem autQ1UnramMax_mulEquiv_frob {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    autQ1UnramMax_mulEquiv.{u} hr0 hr1
      ⟨q1UnramMaxFrob.{u}, q1UnramMaxFrob_mem_AutQ1UnramMax r⟩ = TauCeti.zHat.gen := by
  simp [autQ1UnramMax_mulEquiv]

/-- Unconditional non-degenerate witness for the unramified Galois groups at $n = 3$ and
$r = 1 / 2$. -/
theorem q1UnramGalois_nonvacuity :
    Nat.card (AutQ1UnramPow 3 (1 / 2)) = 3 ∧
      Nonempty (AutQ1UnramMax.{0} (1 / 2) ≃* TauCeti.zHat.{0}) := by
  have hr0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hr1 : (1 / 2 : ℝ) < 1 := by norm_num
  refine ⟨?_, ⟨autQ1UnramMax_mulEquiv hr0 hr1⟩⟩
  rw [Nat.card_congr (autQ1UnramPow_mulEquiv 3 hr0 hr1).toEquiv,
    Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

end Papers.arxiv_2204_00658

