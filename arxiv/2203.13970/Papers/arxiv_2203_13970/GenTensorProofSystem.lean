module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Haoyu Wang, Yanjing Wang, and Yunsong Wang, "An Epistemic Interpretation of Tensor Disjunction",
arXiv:2203.13970 (v1), https://arxiv.org/abs/2203.13970. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2203_13970.GenTensorValidities
public import Papers.arxiv_2203_13970.S5PiCompleteness

/-!
# Proof System $\mathsf{S5KhPAL\Pi^+ G}$: Soundness, Completeness, and Expressivity

Section 5.1 (`arxivtensor.tex`, lines 1401–1406) of `arXiv:2203.13970v1`: Hilbert-style proof
system $\mathsf{S5KhPAL\Pi^+ G}$ (`SKhPALPiGProvable`) extending $\mathsf{S5KhPAL\Pi^+}$ with
the generalized-tensor schemata $\mathtt{Rd\otimes_n^k}$ (`gt`) and
$\mathtt{Kh_{\otimes_n^k}}$ (`khGt`), soundness (`SKhPALPiGProvable.valid`), conservative
translation from `SKhPALPiProvable`, completeness over infinite atom vocabularies
(`SKhPALPiGProvable.complete`, `SKhPALPiGProvable.sound_and_complete`), and equal expressivity
between $\mathbf{PALKh\Pi G}$ and $\mathbf{PALKh\Pi}$
(`PALKhPiGenFormula.equallyExpressive_palKhPi`), proved under standard Lean axioms.

## Main declarations

- Proof system & soundness: `SKhPALPiGProvable`, `SKhPALPiGProvable.valid`.
- Derived combinators: `SKhPALPiGProvable.biimp_refl`, `SKhPALPiGProvable.biimp_symm`,
  `SKhPALPiGProvable.biimp_trans`, `SKhPALPiGProvable.biimp_of_imps`,
  `SKhPALPiGProvable.biimp_and`, `SKhPALPiGProvable.biimp_or`, `SKhPALPiGProvable.biimp_imp`,
  `SKhPALPiGProvable.biimp_k`, `SKhPALPiGProvable.biimp_all`, `SKhPALPiGProvable.biimp_ex`,
  `SKhPALPiGProvable.biimp_exFin`, `SKhPALPiGProvable.biimp_finAnd`,
  `SKhPALPiGProvable.biimp_genTensorExpand`, `SKhPALPiGProvable.biimp_announce`.
- Translation, completeness & expressivity: `eraseTensorToOr`,
  `SKhPALPiProvable.to_skhPALPiG`, `SKhPALPiGProvable.biimp_ofPALKhPi_toPALKhPi`,
  `SKhPALPiGProvable.complete`, `SKhPALPiGProvable.sound_and_complete`,
  `PALKhPiGenFormula.equallyExpressive_palKhPi`.
-/

@[expose] public section

namespace Papers.arxiv_2203_13970

universe u w

/-! ### Proof System $\mathsf{S5KhPAL\Pi^+ G}$ and Soundness -/

section ProofSystemG
variable {P : Type u}

/-- Hilbert-style proof system $\mathsf{S5KhPAL\Pi^+ G}$ for $\mathbf{PALKh\Pi G}$, extending
$\mathsf{S5KhPAL\Pi^+}$ with the generalized tensor schemata $\mathtt{Rd\otimes_n^k}$ (`gt`) and
$\mathtt{Kh_{\otimes_n^k}}$ (`khGt`). -/
inductive SKhPALPiGProvable (P : Type u) : PALKhPiGenFormula P → Prop where
  | taut {φ : PALKhPiGenFormula P} (h : φ.IsPropTaut) : SKhPALPiGProvable P φ
  | tensoror (φ ψ : PALKhPiGenFormula P) :
      SKhPALPiGProvable P ((φ.tensor ψ).biimp (φ.or ψ))
  | distK (φ ψ : PALKhPiGenFormula P) :
      SKhPALPiGProvable P ((PALKhPiGenFormula.k (φ.imp ψ)).imp
        ((PALKhPiGenFormula.k φ).imp (PALKhPiGenFormula.k ψ)))
  | axTK (φ : PALKhPiGenFormula P) :
      SKhPALPiGProvable P ((PALKhPiGenFormula.k φ).imp φ)
  | axTransK (φ : PALKhPiGenFormula P) :
      SKhPALPiGProvable P ((PALKhPiGenFormula.k φ).imp
        (PALKhPiGenFormula.k (PALKhPiGenFormula.k φ)))
  | axEucK (φ : PALKhPiGenFormula P) :
      SKhPALPiGProvable P ((PALKhPiGenFormula.k φ).neg.imp
        (PALKhPiGenFormula.k (PALKhPiGenFormula.k φ).neg))
  | anVar (χ : PALKhPiGenFormula P) (p : P) :
      SKhPALPiGProvable P ((PALKhPiGenFormula.announce χ (.var p)).biimp (χ.imp (.var p)))
  | anBot (χ : PALKhPiGenFormula P) :
      SKhPALPiGProvable P ((PALKhPiGenFormula.announce χ .bot).biimp (χ.imp .bot))
  | anAnd (χ φ ψ : PALKhPiGenFormula P) :
      SKhPALPiGProvable P ((PALKhPiGenFormula.announce χ (φ.and ψ)).biimp
        ((PALKhPiGenFormula.announce χ φ).and (PALKhPiGenFormula.announce χ ψ)))
  | anOr (χ φ ψ : PALKhPiGenFormula P) :
      SKhPALPiGProvable P ((PALKhPiGenFormula.announce χ (φ.or ψ)).biimp
        ((PALKhPiGenFormula.announce χ φ).or (PALKhPiGenFormula.announce χ ψ)))
  | anTensor (χ φ ψ : PALKhPiGenFormula P) :
      SKhPALPiGProvable P ((PALKhPiGenFormula.announce χ (φ.tensor ψ)).biimp
        ((PALKhPiGenFormula.announce χ φ).tensor (PALKhPiGenFormula.announce χ ψ)))
  | anImp (χ φ ψ : PALKhPiGenFormula P) :
      SKhPALPiGProvable P ((PALKhPiGenFormula.announce χ (φ.imp ψ)).biimp
        ((PALKhPiGenFormula.announce χ φ).imp (PALKhPiGenFormula.announce χ ψ)))
  | anK (χ φ : PALKhPiGenFormula P) :
      SKhPALPiGProvable P ((PALKhPiGenFormula.announce χ (PALKhPiGenFormula.k φ)).biimp
        (χ.imp (PALKhPiGenFormula.k (PALKhPiGenFormula.announce χ φ))))
  | anAll {χ φ : PALKhPiGenFormula P} {p : P} (hp : ¬ χ.IsFreeIn p) :
      SKhPALPiGProvable P ((PALKhPiGenFormula.announce χ (PALKhPiGenFormula.all p φ)).biimp
        (PALKhPiGenFormula.all p (PALKhPiGenFormula.announce χ φ)))
  | distA (p : P) (φ ψ : PALKhPiGenFormula P) :
      SKhPALPiGProvable P ((PALKhPiGenFormula.all p (φ.imp ψ)).imp
        ((PALKhPiGenFormula.all p φ).imp (PALKhPiGenFormula.all p ψ)))
  | subforall {p : P} {ψ φ : PALKhPiGenFormula P}
      (hadm : PALKhPiGenFormula.AdmissibleSubst p ψ φ) :
      SKhPALPiGProvable P ((PALKhPiGenFormula.all p φ).imp (φ.substVar p ψ))
  | su {p q : P} (hpq : p ≠ q) :
      SKhPALPiGProvable P (PALKhPiGenFormula.ex p
        ((PALKhPiGenFormula.var p).and
          (PALKhPiGenFormula.all q ((PALKhPiGenFormula.var q).imp
            (PALKhPiGenFormula.k ((PALKhPiGenFormula.var p).imp
              (PALKhPiGenFormula.var q)))))))
  | barcan (p : P) (φ : PALKhPiGenFormula P) :
      SKhPALPiGProvable P ((PALKhPiGenFormula.all p (PALKhPiGenFormula.k φ)).imp
        (PALKhPiGenFormula.k (PALKhPiGenFormula.all p φ)))
  | khK (α : PLGenTensorFormula P) :
      SKhPALPiGProvable P ((PALKhPiGenFormula.kh α).imp
        (PALKhPiGenFormula.k (PALKhPiGenFormula.ofPL α)))
  | kKhp (p : P) :
      SKhPALPiGProvable P ((PALKhPiGenFormula.k (.var p)).imp
        (PALKhPiGenFormula.kh (PLGenTensorFormula.var p)))
  | khBot : SKhPALPiGProvable P ((PALKhPiGenFormula.kh .bot).biimp .bot)
  | khOr (α β : PLGenTensorFormula P) :
      SKhPALPiGProvable P ((PALKhPiGenFormula.kh (α.or β)).biimp
        ((PALKhPiGenFormula.kh α).or (PALKhPiGenFormula.kh β)))
  | khAnd (α β : PLGenTensorFormula P) :
      SKhPALPiGProvable P ((PALKhPiGenFormula.kh (α.and β)).biimp
        ((PALKhPiGenFormula.kh α).and (PALKhPiGenFormula.kh β)))
  | khImp {α β : PLGenTensorFormula P} {p : P} (hpα : p ∉ α.varSet) (hpβ : p ∉ β.varSet) :
      SKhPALPiGProvable P ((PALKhPiGenFormula.kh (α.imp β)).biimp
        (PALKhPiGenFormula.k (PALKhPiGenFormula.all p
          (PALKhPiGenFormula.announce (.var p)
            ((PALKhPiGenFormula.kh α).imp (PALKhPiGenFormula.kh β))))))
  | khTensor {α β : PLGenTensorFormula P} {p : P}
      (hpα : p ∉ α.varSet) (hpβ : p ∉ β.varSet) :
      SKhPALPiGProvable P ((PALKhPiGenFormula.kh (α.tensor β)).biimp
        (PALKhPiGenFormula.ex p (PALKhPiGenFormula.k
          ((PALKhPiGenFormula.announce (.var p) (PALKhPiGenFormula.kh α)).and
            (PALKhPiGenFormula.announce (PALKhPiGenFormula.var p).neg
              (PALKhPiGenFormula.kh β))))))
  | axTransKh (α : PLGenTensorFormula P) :
      SKhPALPiGProvable P ((PALKhPiGenFormula.kh α).imp
        (PALKhPiGenFormula.k (PALKhPiGenFormula.kh α)))
  | axEucKh (α : PLGenTensorFormula P) :
      SKhPALPiGProvable P ((PALKhPiGenFormula.kh α).neg.imp
        (PALKhPiGenFormula.k (PALKhPiGenFormula.kh α).neg))
  | gt {n m : ℕ} (hn : 2 ≤ n) (hk₁ : 1 ≤ m) (hk₂ : m ≤ n)
      (args : Fin n → PALKhPiGenFormula P) :
      SKhPALPiGProvable P ((PALKhPiGenFormula.genTensor n m hn hk₁ hk₂ args).biimp
        (PALKhPiGenFormula.genTensorExpand args m))
  | khGt {n m : ℕ} (hn : 2 ≤ n) (hk₁ : 1 ≤ m) (hk₂ : m ≤ n)
      (args : Fin n → PLGenTensorFormula P) (ps : Fin n → P)
      (hinj : Function.Injective ps) (hfresh : ∀ i j : Fin n, ps i ∉ (args j).varSet) :
      SKhPALPiGProvable P ((PALKhPiGenFormula.kh (.genTensor n m hn hk₁ hk₂ args)).biimp
        (PALKhPiGenFormula.exFin ps
          ((PALKhPiGenFormula.k
              (PALKhPiGenFormula.genTensor n m hn hk₁ hk₂ fun i ↦ .var (ps i))).and
            (PALKhPiGenFormula.finAnd fun i ↦
              PALKhPiGenFormula.k
                (PALKhPiGenFormula.announce (.var (ps i))
                  (PALKhPiGenFormula.kh (args i)))))))
  | mp {φ ψ : PALKhPiGenFormula P} :
      SKhPALPiGProvable P φ → SKhPALPiGProvable P (φ.imp ψ) → SKhPALPiGProvable P ψ
  | necK {φ : PALKhPiGenFormula P} :
      SKhPALPiGProvable P φ → SKhPALPiGProvable P (PALKhPiGenFormula.k φ)
  | gen {p : P} {φ ψ : PALKhPiGenFormula P} (hp : ¬ φ.IsFreeIn p) :
      SKhPALPiGProvable P (φ.imp ψ) →
      SKhPALPiGProvable P (φ.imp (PALKhPiGenFormula.all p ψ))
  | rRE {φ ψ χ χ' : PALKhPiGenFormula P}
      (hr : PALKhPiGenFormula.ReplacesOutsideKh φ ψ χ χ') :
      SKhPALPiGProvable P (φ.biimp ψ) → SKhPALPiGProvable P (χ'.biimp χ)

/-- **Soundness of $\mathsf{S5KhPAL\Pi^+ G}$ (Section 5.1 Theorem)**: every provable
$\mathbf{PALKh\Pi G}$-formula is globally valid across all epistemic models. -/
theorem SKhPALPiGProvable.valid {φ : PALKhPiGenFormula P} (h : SKhPALPiGProvable P φ) :
    φ.Valid.{u, w} := by
  induction h with
  | taut ht => exact ht.valid
  | tensoror φ ψ => intro M x; simp [PALKhPiGenFormula.satisfies_biimp]
  | distK φ ψ => intro M x h₁ h₂ v; exact h₁ v (h₂ v)
  | axTK φ => intro M x h; exact h x
  | axTransK φ => intro M x h _ v; exact h v
  | axEucK φ => intro M x h _; exact h
  | anVar χ p => exact PALKhPiGenFormula.valid_anVar χ p
  | anBot χ => exact PALKhPiGenFormula.valid_anBot χ
  | anAnd χ φ ψ => exact PALKhPiGenFormula.valid_anAnd χ φ ψ
  | anOr χ φ ψ => exact PALKhPiGenFormula.valid_anOr χ φ ψ
  | anTensor χ φ ψ => exact PALKhPiGenFormula.valid_anTensor χ φ ψ
  | anImp χ φ ψ => exact PALKhPiGenFormula.valid_anImp χ φ ψ
  | anK χ φ => exact PALKhPiGenFormula.valid_anK χ φ
  | anAll hp => exact PALKhPiGenFormula.valid_anAll hp
  | distA p φ ψ => intro M x h₁ h₂ U; exact h₁ U (h₂ U)
  | subforall hadm =>
    intro M x hall
    exact (PALKhPiGenFormula.satisfies_substVar_iff hadm M x).mpr (hall _)
  | @su p q hpq =>
    intro M x
    rw [PALKhPiGenFormula.satisfies_ex]
    refine ⟨{x}, ?_, fun U hv v hvp ↦ ?_⟩
    · change x ∈ (M.update p {x}).val p
      rw [EpistemicModel.update_val_self]; rfl
    · let v' : M.World := v
      have hvp' : v' ∈ ((M.update p {x}).update q U).val p := hvp
      rw [EpistemicModel.update_val_of_ne _ U hpq, EpistemicModel.update_val_self] at hvp'
      have hvw : v' = x := Set.mem_singleton_iff.mp hvp'
      change v' ∈ ((M.update p {x}).update q U).val q
      change x ∈ ((M.update p {x}).update q U).val q at hv
      exact hvw.symm ▸ hv
  | barcan p φ => intro M x h v U; exact h U v
  | khK α => exact PALKhPiGenFormula.valid_khK α
  | kKhp p => exact PALKhPiGenFormula.valid_kKhp p
  | khBot => exact PALKhPiGenFormula.valid_khBot
  | khOr α β => exact PALKhPiGenFormula.valid_khOr α β
  | khAnd α β => exact PALKhPiGenFormula.valid_khAnd α β
  | khImp hpα hpβ => exact PALKhPiGenFormula.valid_khImp hpα hpβ
  | khTensor hpα hpβ => exact PALKhPiGenFormula.valid_khTensor hpα hpβ
  | axTransKh α => intro M x h v; exact h
  | axEucKh α => intro M x h v; exact h
  | gt hn hk₁ hk₂ args => exact PALKhPiGenFormula.valid_genTensor_biimp_expand hn hk₁ hk₂ args
  | khGt hn hk₁ hk₂ args ps hinj hfresh =>
    exact PALKhPiGenFormula.valid_kh_genTensor_biimp hn hk₁ hk₂ args ps hinj hfresh
  | mp _ _ ih₁ ih₂ => exact fun M x ↦ ih₂ M x (ih₁ M x)
  | necK _ ih => exact fun M _ v ↦ ih M v
  | gen hp _ ih =>
    intro M x hφ U
    exact ih (M.update _ U) x
      ((PALKhPiGenFormula.satisfies_update_of_not_isFreeIn (U := U) hp).mpr hφ)
  | rRE hr _ ih => exact PALKhPiGenFormula.valid_biimp_of_replacesOutsideKh ih hr

end ProofSystemG

/-! ### Derived Congruence Combinators in $\mathsf{S5KhPAL\Pi^+ G}$ -/

section DerivedSKhPALPiG
variable {P : Type u}

private lemma genBiimp_def (φ ψ : PALKhPiGenFormula P) :
    φ.biimp ψ = (φ.imp ψ).and (ψ.imp φ) := rfl
private lemma genTop_def :
    (PALKhPiGenFormula.top : PALKhPiGenFormula P) =
      (.bot : PALKhPiGenFormula P).imp .bot := rfl
private lemma genEx_def (p : P) (φ : PALKhPiGenFormula P) :
    PALKhPiGenFormula.ex p φ = (PALKhPiGenFormula.all p φ.neg).neg := rfl
private lemma listAnd_nil :
    (PALKhPiGenFormula.listAnd ([] : List (PALKhPiGenFormula P))) =
      PALKhPiGenFormula.top := rfl
private lemma listAnd_cons (φ : PALKhPiGenFormula P) (fs : List (PALKhPiGenFormula P)) :
    PALKhPiGenFormula.listAnd (φ :: fs) = φ.and (PALKhPiGenFormula.listAnd fs) := rfl
private lemma listOr_nil :
    (PALKhPiGenFormula.listOr ([] : List (PALKhPiGenFormula P))) = .bot := rfl
private lemma listOr_cons (φ : PALKhPiGenFormula P) (fs : List (PALKhPiGenFormula P)) :
    PALKhPiGenFormula.listOr (φ :: fs) = φ.or (PALKhPiGenFormula.listOr fs) := rfl
private lemma finAnd_def {n : ℕ} (fs : Fin n → PALKhPiGenFormula P) :
    PALKhPiGenFormula.finAnd fs = PALKhPiGenFormula.listAnd (List.ofFn fs) := rfl
private lemma exFin_def {n : ℕ} (ps : Fin n → P) (φ : PALKhPiGenFormula P) :
    PALKhPiGenFormula.exFin ps φ = (List.ofFn ps).foldr PALKhPiGenFormula.ex φ := rfl
private lemma genTensorExpand_def {n : ℕ} (args : Fin n → PALKhPiGenFormula P) (m : ℕ) :
    PALKhPiGenFormula.genTensorExpand args m =
      PALKhPiGenFormula.listOr (((Finset.univ : Finset (Fin n)).powersetCard m).toList.map
        fun I ↦ PALKhPiGenFormula.listAnd (I.toList.map args)) := rfl

lemma SKhPALPiGProvable.biimp_refl (φ : PALKhPiGenFormula P) :
    SKhPALPiGProvable P (φ.biimp φ) :=
  .taut fun b ↦ by simp [genBiimp_def]

lemma SKhPALPiGProvable.biimp_symm {φ ψ : PALKhPiGenFormula P}
    (h : SKhPALPiGProvable P (φ.biimp ψ)) : SKhPALPiGProvable P (ψ.biimp φ) :=
  .mp h (.taut fun b ↦ by
    simp only [genBiimp_def, PALKhPiGenFormula.evalProp_imp, PALKhPiGenFormula.evalProp_and]
    cases φ.evalProp b <;> cases ψ.evalProp b <;> rfl)

lemma SKhPALPiGProvable.biimp_trans {φ ψ χ : PALKhPiGenFormula P}
    (h₁ : SKhPALPiGProvable P (φ.biimp ψ)) (h₂ : SKhPALPiGProvable P (ψ.biimp χ)) :
    SKhPALPiGProvable P (φ.biimp χ) :=
  .mp h₁ (.mp h₂ (.taut fun b ↦ by
    simp only [genBiimp_def, PALKhPiGenFormula.evalProp_imp, PALKhPiGenFormula.evalProp_and]
    cases φ.evalProp b <;> cases ψ.evalProp b <;> cases χ.evalProp b <;> rfl))

lemma SKhPALPiGProvable.biimp_of_imps {φ ψ : PALKhPiGenFormula P}
    (h₁ : SKhPALPiGProvable P (φ.imp ψ)) (h₂ : SKhPALPiGProvable P (ψ.imp φ)) :
    SKhPALPiGProvable P (φ.biimp ψ) :=
  .mp h₁ (.mp h₂ (.taut fun b ↦ by
    simp only [genBiimp_def, PALKhPiGenFormula.evalProp_imp, PALKhPiGenFormula.evalProp_and]
    cases φ.evalProp b <;> cases ψ.evalProp b <;> rfl))

lemma SKhPALPiGProvable.biimp_and {φ₁ φ₂ ψ₁ ψ₂ : PALKhPiGenFormula P}
    (h₁ : SKhPALPiGProvable P (φ₁.biimp φ₂)) (h₂ : SKhPALPiGProvable P (ψ₁.biimp ψ₂)) :
    SKhPALPiGProvable P ((φ₁.and ψ₁).biimp (φ₂.and ψ₂)) :=
  .mp h₁ (.mp h₂ (.taut fun b ↦ by
    simp only [genBiimp_def, PALKhPiGenFormula.evalProp_imp, PALKhPiGenFormula.evalProp_and]
    cases φ₁.evalProp b <;> cases φ₂.evalProp b <;>
      cases ψ₁.evalProp b <;> cases ψ₂.evalProp b <;> rfl))

lemma SKhPALPiGProvable.biimp_or {φ₁ φ₂ ψ₁ ψ₂ : PALKhPiGenFormula P}
    (h₁ : SKhPALPiGProvable P (φ₁.biimp φ₂)) (h₂ : SKhPALPiGProvable P (ψ₁.biimp ψ₂)) :
    SKhPALPiGProvable P ((φ₁.or ψ₁).biimp (φ₂.or ψ₂)) :=
  .mp h₁ (.mp h₂ (.taut fun b ↦ by
    simp only [genBiimp_def, PALKhPiGenFormula.evalProp_imp, PALKhPiGenFormula.evalProp_and,
      PALKhPiGenFormula.evalProp_or]
    cases φ₁.evalProp b <;> cases φ₂.evalProp b <;>
      cases ψ₁.evalProp b <;> cases ψ₂.evalProp b <;> rfl))

lemma SKhPALPiGProvable.biimp_imp {φ₁ φ₂ ψ₁ ψ₂ : PALKhPiGenFormula P}
    (h₁ : SKhPALPiGProvable P (φ₁.biimp φ₂)) (h₂ : SKhPALPiGProvable P (ψ₁.biimp ψ₂)) :
    SKhPALPiGProvable P ((φ₁.imp ψ₁).biimp (φ₂.imp ψ₂)) :=
  .mp h₁ (.mp h₂ (.taut fun b ↦ by
    simp only [genBiimp_def, PALKhPiGenFormula.evalProp_imp, PALKhPiGenFormula.evalProp_and]
    cases φ₁.evalProp b <;> cases φ₂.evalProp b <;>
      cases ψ₁.evalProp b <;> cases ψ₂.evalProp b <;> rfl))

lemma SKhPALPiGProvable.biimp_neg {φ ψ : PALKhPiGenFormula P}
    (h : SKhPALPiGProvable P (φ.biimp ψ)) : SKhPALPiGProvable P (φ.neg.biimp ψ.neg) :=
  biimp_imp h (biimp_refl .bot)

lemma SKhPALPiGProvable.biimp_k {φ ψ : PALKhPiGenFormula P}
    (h : SKhPALPiGProvable P (φ.biimp ψ)) :
    SKhPALPiGProvable P ((PALKhPiGenFormula.k φ).biimp (PALKhPiGenFormula.k ψ)) := by
  have h₁ : SKhPALPiGProvable P (φ.imp ψ) :=
    .mp h (.taut fun b ↦ by
      simp only [genBiimp_def, PALKhPiGenFormula.evalProp_imp, PALKhPiGenFormula.evalProp_and]
      cases φ.evalProp b <;> cases ψ.evalProp b <;> rfl)
  have h₂ : SKhPALPiGProvable P (ψ.imp φ) :=
    .mp h (.taut fun b ↦ by
      simp only [genBiimp_def, PALKhPiGenFormula.evalProp_imp, PALKhPiGenFormula.evalProp_and]
      cases φ.evalProp b <;> cases ψ.evalProp b <;> rfl)
  have hk₁ := SKhPALPiGProvable.mp (.necK h₁) (.distK φ ψ)
  have hk₂ := SKhPALPiGProvable.mp (.necK h₂) (.distK ψ φ)
  exact biimp_of_imps hk₁ hk₂

lemma SKhPALPiGProvable.all_imp_all (p : P) {φ ψ : PALKhPiGenFormula P}
    (h : SKhPALPiGProvable P (φ.imp ψ)) :
    SKhPALPiGProvable P ((PALKhPiGenFormula.all p φ).imp (PALKhPiGenFormula.all p ψ)) := by
  have htop : SKhPALPiGProvable P (PALKhPiGenFormula.top.imp (φ.imp ψ)) :=
    .mp h (.taut fun b ↦ by
      simp only [PALKhPiGenFormula.evalProp_imp, PALKhPiGenFormula.evalProp_top]
      cases φ.evalProp b <;> cases ψ.evalProp b <;> rfl)
  have hnf : ¬ (PALKhPiGenFormula.top : PALKhPiGenFormula P).IsFreeIn p := by
    rintro (h' | h') <;> exact h'
  have hgen := SKhPALPiGProvable.gen hnf htop
  have hall : SKhPALPiGProvable P (PALKhPiGenFormula.all p (φ.imp ψ)) :=
    .mp (.taut fun b ↦ by simp) hgen
  exact .mp hall (.distA p φ ψ)

lemma SKhPALPiGProvable.biimp_all (p : P) {φ ψ : PALKhPiGenFormula P}
    (h : SKhPALPiGProvable P (φ.biimp ψ)) :
    SKhPALPiGProvable P ((PALKhPiGenFormula.all p φ).biimp (PALKhPiGenFormula.all p ψ)) := by
  have h₁ : SKhPALPiGProvable P ((PALKhPiGenFormula.all p φ).imp (PALKhPiGenFormula.all p ψ)) :=
    all_imp_all p (.mp h (.taut fun b ↦ by
      simp only [genBiimp_def, PALKhPiGenFormula.evalProp_imp, PALKhPiGenFormula.evalProp_and]
      cases φ.evalProp b <;> cases ψ.evalProp b <;> rfl))
  have h₂ : SKhPALPiGProvable P ((PALKhPiGenFormula.all p ψ).imp (PALKhPiGenFormula.all p φ)) :=
    all_imp_all p (.mp h (.taut fun b ↦ by
      simp only [genBiimp_def, PALKhPiGenFormula.evalProp_imp, PALKhPiGenFormula.evalProp_and]
      cases φ.evalProp b <;> cases ψ.evalProp b <;> rfl))
  exact biimp_of_imps h₁ h₂

lemma SKhPALPiGProvable.biimp_ex (p : P) {φ ψ : PALKhPiGenFormula P}
    (h : SKhPALPiGProvable P (φ.biimp ψ)) :
    SKhPALPiGProvable P ((PALKhPiGenFormula.ex p φ).biimp (PALKhPiGenFormula.ex p ψ)) := by
  rw [genEx_def, genEx_def]
  exact biimp_neg (biimp_all p (biimp_neg h))

lemma SKhPALPiGProvable.biimp_announce {χ₁ χ₂ φ₁ φ₂ : PALKhPiGenFormula P}
    (hχ : SKhPALPiGProvable P (χ₁.biimp χ₂)) (hφ : SKhPALPiGProvable P (φ₁.biimp φ₂)) :
    SKhPALPiGProvable P
      ((PALKhPiGenFormula.announce χ₁ φ₁).biimp (PALKhPiGenFormula.announce χ₂ φ₂)) :=
  biimp_trans (biimp_symm (.rRE (.announce .hit (.refl φ₁)) hχ))
    (biimp_symm (.rRE (.announce (.refl χ₂) .hit) hφ))

private lemma biimp_listAnd_map {α : Type*} (l : List α) {f g : α → PALKhPiGenFormula P}
    (h : ∀ a ∈ l, SKhPALPiGProvable P ((f a).biimp (g a))) :
    SKhPALPiGProvable P
      ((PALKhPiGenFormula.listAnd (l.map f)).biimp (PALKhPiGenFormula.listAnd (l.map g))) := by
  induction l with
  | nil => exact SKhPALPiGProvable.biimp_refl .top
  | cons a tl ih =>
    simp only [List.map_cons, listAnd_cons]
    exact SKhPALPiGProvable.biimp_and (h a List.mem_cons_self)
      (ih fun x hx ↦ h x (List.mem_cons_of_mem _ hx))

private lemma biimp_listOr_map {α : Type*} (l : List α) {f g : α → PALKhPiGenFormula P}
    (h : ∀ a ∈ l, SKhPALPiGProvable P ((f a).biimp (g a))) :
    SKhPALPiGProvable P
      ((PALKhPiGenFormula.listOr (l.map f)).biimp (PALKhPiGenFormula.listOr (l.map g))) := by
  induction l with
  | nil => exact SKhPALPiGProvable.biimp_refl .bot
  | cons a tl ih =>
    simp only [List.map_cons, listOr_cons]
    exact SKhPALPiGProvable.biimp_or (h a List.mem_cons_self)
      (ih fun x hx ↦ h x (List.mem_cons_of_mem _ hx))

lemma SKhPALPiGProvable.biimp_finAnd :
    ∀ {n : ℕ} {fs gs : Fin n → PALKhPiGenFormula P},
      (∀ i : Fin n, SKhPALPiGProvable P ((fs i).biimp (gs i))) →
      SKhPALPiGProvable P ((PALKhPiGenFormula.finAnd fs).biimp (PALKhPiGenFormula.finAnd gs))
  | 0, _, _, _ => biimp_refl _
  | _ + 1, fs, gs, h => by
    simp only [finAnd_def, List.ofFn_succ, listAnd_cons]
    exact biimp_and (h 0) (biimp_finAnd fun j ↦ h j.succ)

lemma SKhPALPiGProvable.biimp_exFin :
    ∀ {n : ℕ} {ps : Fin n → P} {φ ψ : PALKhPiGenFormula P},
      SKhPALPiGProvable P (φ.biimp ψ) →
      SKhPALPiGProvable P
        ((PALKhPiGenFormula.exFin ps φ).biimp (PALKhPiGenFormula.exFin ps ψ))
  | 0, _, _, _, h => h
  | _ + 1, ps, _, _, h => by
    simp only [exFin_def, List.ofFn_succ, List.foldr_cons]
    exact biimp_ex (ps 0) (biimp_exFin h)

lemma SKhPALPiGProvable.biimp_genTensorExpand {n : ℕ} {args args' : Fin n → PALKhPiGenFormula P}
    (m : ℕ) (h : ∀ i : Fin n, SKhPALPiGProvable P ((args i).biimp (args' i))) :
    SKhPALPiGProvable P
      ((PALKhPiGenFormula.genTensorExpand args m).biimp
        (PALKhPiGenFormula.genTensorExpand args' m)) := by
  rw [genTensorExpand_def, genTensorExpand_def]
  exact biimp_listOr_map _ fun I _ ↦ biimp_listAnd_map _ fun i _ ↦ h i

end DerivedSKhPALPiG

/-! ### Embedding $\mathsf{S5KhPAL\Pi^+}$ into $\mathsf{S5KhPAL\Pi^+ G}$ -/

section EmbedSKhPALPi
variable {P : Type u}

/-- Syntactic erasure of top-level binary tensor $\varphi \otimes \psi$ to classical disjunction
$\varphi \lor \psi$ outside $\mathsf{K}$, $\mathsf{Kh}$, $\forall$, and $[\cdot]$. -/
def eraseTensorToOr : PALKhPiFormula P → PALKhPiFormula P
  | .and φ ψ => (eraseTensorToOr φ).and (eraseTensorToOr ψ)
  | .or φ ψ => (eraseTensorToOr φ).or (eraseTensorToOr ψ)
  | .tensor φ ψ => (eraseTensorToOr φ).or (eraseTensorToOr ψ)
  | .imp φ ψ => (eraseTensorToOr φ).imp (eraseTensorToOr ψ)
  | φ => φ

private lemma evalProp_ofPALKhPi_eraseTensorToOr (b : PALKhPiGenFormula P → Bool)
    (φ : PALKhPiFormula P) :
    (PALKhPiGenFormula.ofPALKhPi (eraseTensorToOr φ)).evalProp b =
      φ.evalProp (fun θ ↦ b (PALKhPiGenFormula.ofPALKhPi θ)) := by
  induction φ with
  | var _ | bot | k _ | kh _ | all _ _ | announce _ _ => rfl
  | and φ₁ φ₂ ih₁ ih₂ =>
    have hL : (PALKhPiGenFormula.ofPALKhPi (eraseTensorToOr (φ₁.and φ₂))).evalProp b =
        ((PALKhPiGenFormula.ofPALKhPi (eraseTensorToOr φ₁)).evalProp b &&
          (PALKhPiGenFormula.ofPALKhPi (eraseTensorToOr φ₂)).evalProp b) := rfl
    rw [hL, PALKhPiFormula.evalProp_and, ih₁, ih₂]
  | or φ₁ φ₂ ih₁ ih₂ =>
    have hL : (PALKhPiGenFormula.ofPALKhPi (eraseTensorToOr (φ₁.or φ₂))).evalProp b =
        ((PALKhPiGenFormula.ofPALKhPi (eraseTensorToOr φ₁)).evalProp b ||
          (PALKhPiGenFormula.ofPALKhPi (eraseTensorToOr φ₂)).evalProp b) := rfl
    rw [hL, PALKhPiFormula.evalProp_or, ih₁, ih₂]
  | tensor φ₁ φ₂ ih₁ ih₂ =>
    have hLT : (PALKhPiGenFormula.ofPALKhPi (eraseTensorToOr (φ₁.tensor φ₂))).evalProp b =
        ((PALKhPiGenFormula.ofPALKhPi (eraseTensorToOr φ₁)).evalProp b ||
          (PALKhPiGenFormula.ofPALKhPi (eraseTensorToOr φ₂)).evalProp b) := rfl
    rw [hLT, PALKhPiFormula.evalProp_tensor, ih₁, ih₂]
  | imp φ₁ φ₂ ih₁ ih₂ =>
    have hL : (PALKhPiGenFormula.ofPALKhPi (eraseTensorToOr (φ₁.imp φ₂))).evalProp b =
        (!((PALKhPiGenFormula.ofPALKhPi (eraseTensorToOr φ₁)).evalProp b) ||
          (PALKhPiGenFormula.ofPALKhPi (eraseTensorToOr φ₂)).evalProp b) := rfl
    rw [hL, PALKhPiFormula.evalProp_imp, ih₁, ih₂]

private lemma biimp_ofPALKhPi_eraseTensorToOr (φ : PALKhPiFormula P) :
    SKhPALPiGProvable P
      ((PALKhPiGenFormula.ofPALKhPi φ).biimp
        (PALKhPiGenFormula.ofPALKhPi (eraseTensorToOr φ))) := by
  induction φ with
  | var _ | bot | k _ | kh _ | all _ _ | announce _ _ =>
    exact SKhPALPiGProvable.biimp_refl _
  | and _ _ ih₁ ih₂ => exact SKhPALPiGProvable.biimp_and ih₁ ih₂
  | or _ _ ih₁ ih₂ => exact SKhPALPiGProvable.biimp_or ih₁ ih₂
  | imp _ _ ih₁ ih₂ => exact SKhPALPiGProvable.biimp_imp ih₁ ih₂
  | tensor φ₁ φ₂ ih₁ ih₂ =>
    exact SKhPALPiGProvable.biimp_trans
      (.tensoror (PALKhPiGenFormula.ofPALKhPi φ₁) (PALKhPiGenFormula.ofPALKhPi φ₂))
      (SKhPALPiGProvable.biimp_or ih₁ ih₂)

private lemma varSet_ofPLTensor (α : PLTensorFormula P) :
    (PLGenTensorFormula.ofPLTensor α).varSet = α.varSet := by
  induction α with
  | var _ => rfl
  | bot => rfl
  | and α₁ α₂ ih₁ ih₂ | or α₁ α₂ ih₁ ih₂ | imp α₁ α₂ ih₁ ih₂ =>
    change (PLGenTensorFormula.ofPLTensor α₁).varSet ∪
        (PLGenTensorFormula.ofPLTensor α₂).varSet = α₁.varSet ∪ α₂.varSet
    rw [ih₁, ih₂]
  | tensor α₁ α₂ ih₁ ih₂ =>
    change (⋃ i : Fin 2, (![PLGenTensorFormula.ofPLTensor α₁,
        PLGenTensorFormula.ofPLTensor α₂] i).varSet) = α₁.varSet ∪ α₂.varSet
    ext p
    simp only [Set.mem_iUnion, Fin.exists_fin_two]
    change p ∈ (PLGenTensorFormula.ofPLTensor α₁).varSet ∨
        p ∈ (PLGenTensorFormula.ofPLTensor α₂).varSet ↔ p ∈ α₁.varSet ∪ α₂.varSet
    rw [ih₁, ih₂]; rfl

private lemma ofPALKhPi_ofPL (α : PLTensorFormula P) :
    PALKhPiGenFormula.ofPALKhPi (PALKhPiFormula.ofPL α) =
      PALKhPiGenFormula.ofPL (PLGenTensorFormula.ofPLTensor α) := by
  induction α with
  | var _ | bot => rfl
  | and _ _ ih₁ ih₂ =>
    change (PALKhPiGenFormula.ofPALKhPi (PALKhPiFormula.ofPL _)).and _ = _
    rw [ih₁, ih₂]; rfl
  | or _ _ ih₁ ih₂ =>
    change (PALKhPiGenFormula.ofPALKhPi (PALKhPiFormula.ofPL _)).or _ = _
    rw [ih₁, ih₂]; rfl
  | imp _ _ ih₁ ih₂ =>
    change (PALKhPiGenFormula.ofPALKhPi (PALKhPiFormula.ofPL _)).imp _ = _
    rw [ih₁, ih₂]; rfl
  | tensor α₁ α₂ ih₁ ih₂ =>
    change (PALKhPiGenFormula.ofPALKhPi (PALKhPiFormula.ofPL α₁)).tensor
        (PALKhPiGenFormula.ofPALKhPi (PALKhPiFormula.ofPL α₂)) =
      PALKhPiGenFormula.genTensor 2 1 _ _ _
        fun i ↦ PALKhPiGenFormula.ofPL (![PLGenTensorFormula.ofPLTensor α₁,
          PLGenTensorFormula.ofPLTensor α₂] i)
    rw [ih₁, ih₂]
    change PALKhPiGenFormula.genTensor 2 1 _ _ _
        ![PALKhPiGenFormula.ofPL (PLGenTensorFormula.ofPLTensor α₁),
          PALKhPiGenFormula.ofPL (PLGenTensorFormula.ofPLTensor α₂)] = _
    congr 1; funext i; fin_cases i <;> rfl

private lemma isFreeIn_ofPALKhPi (φ : PALKhPiFormula P) (p : P) :
    (PALKhPiGenFormula.ofPALKhPi φ).IsFreeIn p ↔ φ.IsFreeIn p := by
  induction φ with
  | var _ | bot => exact Iff.rfl
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ | announce _ _ ih₁ ih₂ =>
    exact or_congr ih₁ ih₂
  | tensor _ _ ih₁ ih₂ =>
    change (∃ i : Fin 2, (![PALKhPiGenFormula.ofPALKhPi _,
        PALKhPiGenFormula.ofPALKhPi _] i).IsFreeIn p) ↔ _
    rw [Fin.exists_fin_two]
    exact (or_congr ih₁ ih₂).trans (PALKhPiFormula.isFreeIn_tensor _ _ p).symm
  | k _ ih => exact ih
  | kh α =>
    change p ∈ (PLGenTensorFormula.ofPLTensor α).varSet ↔ p ∈ α.varSet
    rw [varSet_ofPLTensor]
  | all _ _ ih => exact and_congr_right fun _ ↦ ih

private lemma isClassicalProp_ofPALKhPi (ψ : PALKhPiFormula P) :
    (PALKhPiGenFormula.ofPALKhPi ψ).IsClassicalProp ↔ ψ.IsClassicalProp := by
  induction ψ with
  | var _ | bot | k _ | kh _ | all _ _ | announce _ _ => exact Iff.rfl
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ => exact and_congr ih₁ ih₂
  | tensor _ _ ih₁ ih₂ =>
    change (∀ i : Fin 2, (![PALKhPiGenFormula.ofPALKhPi _,
        PALKhPiGenFormula.ofPALKhPi _] i).IsClassicalProp) ↔ _
    rw [Fin.forall_fin_two]
    exact and_congr ih₁ ih₂

private lemma isFreeFor_ofPALKhPi (ψ φ : PALKhPiFormula P) (p : P) :
    (PALKhPiGenFormula.ofPALKhPi ψ).IsFreeFor p (PALKhPiGenFormula.ofPALKhPi φ) ↔
      ψ.IsFreeFor p φ := by
  induction φ with
  | var _ | bot | kh _ => exact Iff.rfl
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ | announce _ _ ih₁ ih₂ =>
    exact and_congr ih₁ ih₂
  | tensor _ _ ih₁ ih₂ =>
    change (∀ i : Fin 2, (PALKhPiGenFormula.ofPALKhPi ψ).IsFreeFor p
        (![PALKhPiGenFormula.ofPALKhPi _, PALKhPiGenFormula.ofPALKhPi _] i)) ↔ _
    rw [Fin.forall_fin_two]
    exact and_congr ih₁ ih₂
  | k _ ih => exact ih
  | all q φ' ih =>
    exact or_congr Iff.rfl (and_congr
      (imp_congr (isFreeIn_ofPALKhPi φ' p) (not_congr (isFreeIn_ofPALKhPi ψ q))) ih)

private lemma occursFreeInKh_ofPALKhPi (φ : PALKhPiFormula P) (p : P) :
    (PALKhPiGenFormula.ofPALKhPi φ).OccursFreeInKh p ↔ φ.OccursFreeInKh p := by
  induction φ with
  | var _ | bot => exact Iff.rfl
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ | announce _ _ ih₁ ih₂ =>
    exact or_congr ih₁ ih₂
  | tensor _ _ ih₁ ih₂ =>
    change (∃ i : Fin 2, (![PALKhPiGenFormula.ofPALKhPi _,
        PALKhPiGenFormula.ofPALKhPi _] i).OccursFreeInKh p) ↔ _
    rw [Fin.exists_fin_two]
    exact or_congr ih₁ ih₂
  | k _ ih => exact ih
  | kh α =>
    change p ∈ (PLGenTensorFormula.ofPLTensor α).varSet ↔ p ∈ α.varSet
    rw [varSet_ofPLTensor]
  | all _ _ ih => exact and_congr_right fun _ ↦ ih

private lemma occursFreeInAnnounceBody_ofPALKhPi (φ : PALKhPiFormula P) (p : P) :
    (PALKhPiGenFormula.ofPALKhPi φ).OccursFreeInAnnounceBody p ↔
      φ.OccursFreeInAnnounceBody p := by
  induction φ with
  | var _ | bot | kh _ => exact Iff.rfl
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ => exact or_congr ih₁ ih₂
  | tensor _ _ ih₁ ih₂ =>
    change (∃ i : Fin 2, (![PALKhPiGenFormula.ofPALKhPi _,
        PALKhPiGenFormula.ofPALKhPi _] i).OccursFreeInAnnounceBody p) ↔ _
    rw [Fin.exists_fin_two]
    exact or_congr ih₁ ih₂
  | k _ ih => exact ih
  | all _ _ ih => exact and_congr_right fun _ ↦ ih
  | announce _ ψ ih₁ _ => exact or_congr ih₁ (isFreeIn_ofPALKhPi ψ p)

private lemma admissibleSubst_ofPALKhPi {p : P} {ψ φ : PALKhPiFormula P}
    (hadm : PALKhPiFormula.AdmissibleSubst p ψ φ) :
    PALKhPiGenFormula.AdmissibleSubst p (PALKhPiGenFormula.ofPALKhPi ψ)
      (PALKhPiGenFormula.ofPALKhPi φ) := by
  refine ⟨(isFreeFor_ofPALKhPi ψ φ p).mpr hadm.1, ?_⟩
  rcases hadm.2 with ⟨q, rfl⟩ | ⟨hk, ha⟩
  · exact Or.inl ⟨q, rfl⟩
  · refine Or.inr ⟨mt (occursFreeInKh_ofPALKhPi φ p).mp hk, ?_⟩
    exact ha.imp (mt (occursFreeInAnnounceBody_ofPALKhPi φ p).mp)
      (isClassicalProp_ofPALKhPi ψ).mpr

private lemma substVar_ofPALKhPi (p : P) (ψ φ : PALKhPiFormula P) :
    (PALKhPiGenFormula.ofPALKhPi φ).substVar p (PALKhPiGenFormula.ofPALKhPi ψ) =
      PALKhPiGenFormula.ofPALKhPi (φ.substVar p ψ) := by
  induction φ with
  | var q =>
    by_cases h : q = p
    · subst h; rw [PALKhPiFormula.substVar_var_self]
      change (PALKhPiGenFormula.var q).substVar q (PALKhPiGenFormula.ofPALKhPi ψ) = _
      rw [PALKhPiGenFormula.substVar_var_self]
    · rw [PALKhPiFormula.substVar_var_of_ne h]
      change (PALKhPiGenFormula.var q).substVar p (PALKhPiGenFormula.ofPALKhPi ψ) = _
      rw [PALKhPiGenFormula.substVar_var_of_ne h]; rfl
  | bot => rfl
  | and _ _ ih₁ ih₂ =>
    change ((PALKhPiGenFormula.ofPALKhPi _).substVar p _).and _ = _
    rw [ih₁, ih₂]; rfl
  | or _ _ ih₁ ih₂ =>
    change ((PALKhPiGenFormula.ofPALKhPi _).substVar p _).or _ = _
    rw [ih₁, ih₂]; rfl
  | imp _ _ ih₁ ih₂ =>
    change ((PALKhPiGenFormula.ofPALKhPi _).substVar p _).imp _ = _
    rw [ih₁, ih₂]; rfl
  | tensor φ₁ φ₂ ih₁ ih₂ =>
    change PALKhPiGenFormula.genTensor 2 1 _ _ _
        (fun i ↦ (![PALKhPiGenFormula.ofPALKhPi φ₁,
          PALKhPiGenFormula.ofPALKhPi φ₂] i).substVar p (PALKhPiGenFormula.ofPALKhPi ψ)) =
      PALKhPiGenFormula.genTensor 2 1 _ _ _
        ![PALKhPiGenFormula.ofPALKhPi (φ₁.substVar p ψ),
          PALKhPiGenFormula.ofPALKhPi (φ₂.substVar p ψ)]
    congr 1; funext i; fin_cases i
    · exact ih₁
    · exact ih₂
  | k _ ih =>
    change PALKhPiGenFormula.k ((PALKhPiGenFormula.ofPALKhPi _).substVar p _) = _
    rw [ih]; rfl
  | kh α =>
    change (match (PALKhPiGenFormula.ofPALKhPi ψ).toPLGen? with
        | some β => PALKhPiGenFormula.kh (PLGenTensorFormula.substSingle p β
            (PLGenTensorFormula.ofPLTensor α))
        | none => PALKhPiGenFormula.kh (PLGenTensorFormula.ofPLTensor α)) =
      PALKhPiGenFormula.ofPALKhPi (match ψ.toPL? with
        | some β => .kh (PLTensorFormula.substSingle p β α)
        | none => .kh α)
    rw [PALKhPiGenFormula.toPLGen?_ofPALKhPi]
    cases ψ.toPL? with
    | none => rfl
    | some β =>
      exact congrArg PALKhPiGenFormula.kh (PLGenTensorFormula.substSingle_ofPLTensor p β α)
  | all q φ' ih =>
    by_cases h : q = p
    · subst h; rw [PALKhPiFormula.substVar_all_self]
      change (PALKhPiGenFormula.all q (PALKhPiGenFormula.ofPALKhPi φ')).substVar q _ = _
      rw [PALKhPiGenFormula.substVar_all_self]; rfl
    · rw [PALKhPiFormula.substVar_all_of_ne h]
      change (PALKhPiGenFormula.all q (PALKhPiGenFormula.ofPALKhPi φ')).substVar p _ = _
      rw [PALKhPiGenFormula.substVar_all_of_ne h, ih]; rfl
  | announce _ _ ih₁ ih₂ =>
    change PALKhPiGenFormula.announce ((PALKhPiGenFormula.ofPALKhPi _).substVar p _) _ = _
    rw [ih₁, ih₂]; rfl

private lemma replacesOutsideKh_ofPALKhPi {φ ψ χ χ' : PALKhPiFormula P}
    (hr : PALKhPiFormula.ReplacesOutsideKh φ ψ χ χ') :
    PALKhPiGenFormula.ReplacesOutsideKh
      (PALKhPiGenFormula.ofPALKhPi φ) (PALKhPiGenFormula.ofPALKhPi ψ)
      (PALKhPiGenFormula.ofPALKhPi χ) (PALKhPiGenFormula.ofPALKhPi χ') := by
  induction hr with
  | refl _ => exact .refl _
  | hit => exact .hit
  | and _ _ ih₁ ih₂ => exact .and ih₁ ih₂
  | or _ _ ih₁ ih₂ => exact .or ih₁ ih₂
  | tensor _ _ ih₁ ih₂ =>
    exact .genTensor _ _ _ fun i ↦ by fin_cases i <;> assumption
  | imp _ _ ih₁ ih₂ => exact .imp ih₁ ih₂
  | k _ ih => exact .k ih
  | all p _ ih => exact .all p ih
  | announce _ _ ih₁ ih₂ => exact .announce ih₁ ih₂

/-- **Embedding $\mathsf{S5KhPAL\Pi^+} \subseteq \mathsf{S5KhPAL\Pi^+ G}$**: every theorem of
`SKhPALPiProvable` embeds into `SKhPALPiGProvable` via `PALKhPiGenFormula.ofPALKhPi`. -/
theorem SKhPALPiProvable.to_skhPALPiG {φ : PALKhPiFormula P} (h : SKhPALPiProvable P φ) :
    SKhPALPiGProvable P (PALKhPiGenFormula.ofPALKhPi φ) := by
  induction h with
  | @taut ψ ht =>
    have hpt : (PALKhPiGenFormula.ofPALKhPi (eraseTensorToOr ψ)).IsPropTaut := fun b ↦ by
      rw [evalProp_ofPALKhPi_eraseTensorToOr]
      exact ht (fun θ ↦ b (PALKhPiGenFormula.ofPALKhPi θ))
    have hbi := biimp_ofPALKhPi_eraseTensorToOr ψ
    exact .mp (.taut hpt) (.mp hbi (.taut fun b ↦ by
      simp only [genBiimp_def, PALKhPiGenFormula.evalProp_imp, PALKhPiGenFormula.evalProp_and]
      cases (PALKhPiGenFormula.ofPALKhPi ψ).evalProp b <;>
        cases (PALKhPiGenFormula.ofPALKhPi (eraseTensorToOr ψ)).evalProp b <;> rfl))
  | tensoror φ ψ => exact .tensoror _ _
  | distK φ ψ => exact .distK _ _
  | axTK φ => exact .axTK _
  | axTransK φ => exact .axTransK _
  | axEucK φ => exact .axEucK _
  | anVar χ p => exact .anVar _ p
  | anBot χ => exact .anBot _
  | anAnd χ φ ψ => exact .anAnd _ _ _
  | anOr χ φ ψ => exact .anOr _ _ _
  | anTensor χ φ ψ => exact .anTensor _ _ _
  | anImp χ φ ψ => exact .anImp _ _ _
  | anK χ φ => exact .anK _ _
  | anAll hp => exact .anAll (mt (isFreeIn_ofPALKhPi _ _).mp hp)
  | distA p φ ψ => exact .distA p _ _
  | @subforall p ψ φ hadm =>
    change SKhPALPiGProvable P ((PALKhPiGenFormula.all p (PALKhPiGenFormula.ofPALKhPi φ)).imp
      (PALKhPiGenFormula.ofPALKhPi (φ.substVar p ψ)))
    rw [← substVar_ofPALKhPi]
    exact .subforall (admissibleSubst_ofPALKhPi hadm)
  | su hpq => exact .su hpq
  | barcan p φ => exact .barcan p _
  | khK α =>
    change SKhPALPiGProvable P ((PALKhPiGenFormula.kh (PLGenTensorFormula.ofPLTensor α)).imp
      (PALKhPiGenFormula.k (PALKhPiGenFormula.ofPALKhPi (PALKhPiFormula.ofPL α))))
    rw [ofPALKhPi_ofPL]
    exact .khK (PLGenTensorFormula.ofPLTensor α)
  | kKhp p => exact .kKhp p
  | khBot => exact .khBot
  | khOr α β => exact .khOr _ _
  | khAnd α β => exact .khAnd _ _
  | khImp hpα hpβ =>
    exact .khImp (by rwa [varSet_ofPLTensor]) (by rwa [varSet_ofPLTensor])
  | khTensor hpα hpβ =>
    exact .khTensor (by rwa [varSet_ofPLTensor]) (by rwa [varSet_ofPLTensor])
  | axTransKh α => exact .axTransKh _
  | axEucKh α => exact .axEucKh _
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | necK _ ih => exact .necK ih
  | gen hp _ ih => exact .gen (mt (isFreeIn_ofPALKhPi _ _).mp hp) ih
  | rRE hr _ ih => exact .rRE (replacesOutsideKh_ofPALKhPi hr) ih

end EmbedSKhPALPi

/-! ### Completeness and Expressive Equivalence ($\mathbf{PALKh\Pi G} \equiv \mathbf{PALKh\Pi}$) -/

section CompletenessG
variable {P : Type u} [Infinite P]

private lemma freshFinVars_injective (L : List P) (n : ℕ) :
    Function.Injective (PALKhPiGenFormula.freshFinVars L n) := fun i j hij ↦
  Fin.ext (by simpa using congrArg Fin.val ((List.nodup_iff_injective_get.mp
    (PALKhPiGenFormula.freshVarList_prop L n).2.1) hij))

private lemma freshFinVars_notMem (L : List P) (n : ℕ) (i : Fin n) :
    PALKhPiGenFormula.freshFinVars L n i ∉ L :=
  (PALKhPiGenFormula.freshVarList_prop L n).2.2 _ (List.get_mem _ _)

private lemma kh_biimp_ofPALKhPi_khToPALKhPi (α : PLGenTensorFormula P) :
    SKhPALPiGProvable P
      ((PALKhPiGenFormula.kh α).biimp
        (PALKhPiGenFormula.ofPALKhPi (PALKhPiGenFormula.khToPALKhPi α))) := by
  induction α with
  | var p =>
    change SKhPALPiGProvable P
      ((PALKhPiGenFormula.kh (PLGenTensorFormula.var p)).biimp
        (PALKhPiGenFormula.k (.var p)))
    exact SKhPALPiGProvable.biimp_of_imps (.khK (.var p)) (.kKhp p)
  | bot => exact .khBot
  | and α β ih₁ ih₂ =>
    exact SKhPALPiGProvable.biimp_trans (.khAnd α β) (SKhPALPiGProvable.biimp_and ih₁ ih₂)
  | or α β ih₁ ih₂ =>
    exact SKhPALPiGProvable.biimp_trans (.khOr α β) (SKhPALPiGProvable.biimp_or ih₁ ih₂)
  | imp α β ih₁ ih₂ =>
    let p : P := freshVar (α.varList ++ β.varList)
    have hp : p ∉ α.varList ++ β.varList := freshVar_notMem (α.varList ++ β.varList)
    have hpα : p ∉ α.varSet := fun hm ↦
      hp (List.mem_append_left _ (PLGenTensorFormula.mem_varList_iff.mpr hm))
    have hpβ : p ∉ β.varSet := fun hm ↦
      hp (List.mem_append_right _ (PLGenTensorFormula.mem_varList_iff.mpr hm))
    exact SKhPALPiGProvable.biimp_trans (.khImp hpα hpβ)
      (SKhPALPiGProvable.biimp_k (SKhPALPiGProvable.biimp_all p
        (SKhPALPiGProvable.biimp_announce (SKhPALPiGProvable.biimp_refl (.var p))
          (SKhPALPiGProvable.biimp_imp ih₁ ih₂))))
  | genTensor n m hn hk₁ hk₂ args ih =>
    let L := (List.finRange n).flatMap fun i ↦ (args i).varList
    let ps := PALKhPiGenFormula.freshFinVars L n
    have hinj : Function.Injective ps := freshFinVars_injective L n
    have hfresh : ∀ i j : Fin n, ps i ∉ (args j).varSet := fun i j hij ↦
      freshFinVars_notMem L n i
        (List.mem_flatMap.mpr ⟨j, List.mem_finRange j, PLGenTensorFormula.mem_varList_iff.mpr hij⟩)
    have hkh : SKhPALPiGProvable P
        ((PALKhPiGenFormula.kh (.genTensor n m hn hk₁ hk₂ args)).biimp
          (PALKhPiGenFormula.exFin ps
            ((PALKhPiGenFormula.k
                (PALKhPiGenFormula.genTensor n m hn hk₁ hk₂ fun i ↦ .var (ps i))).and
              (PALKhPiGenFormula.finAnd fun i ↦
                PALKhPiGenFormula.k
                  (PALKhPiGenFormula.announce (.var (ps i))
                    (PALKhPiGenFormula.kh (args i))))))) :=
      .khGt hn hk₁ hk₂ args ps hinj hfresh
    have hbody : SKhPALPiGProvable P
        (((PALKhPiGenFormula.k
              (PALKhPiGenFormula.genTensor n m hn hk₁ hk₂ fun i ↦ .var (ps i))).and
            (PALKhPiGenFormula.finAnd fun i ↦
              PALKhPiGenFormula.k
                (PALKhPiGenFormula.announce (.var (ps i)) (PALKhPiGenFormula.kh (args i))))).biimp
          ((PALKhPiGenFormula.k (PALKhPiGenFormula.genTensorExpand (fun i ↦ .var (ps i)) m)).and
            (PALKhPiGenFormula.finAnd fun i ↦
              PALKhPiGenFormula.k (PALKhPiGenFormula.announce (.var (ps i))
                (PALKhPiGenFormula.ofPALKhPi (PALKhPiGenFormula.khToPALKhPi (args i))))))) :=
      SKhPALPiGProvable.biimp_and
        (SKhPALPiGProvable.biimp_k (.gt hn hk₁ hk₂ fun i ↦ .var (ps i)))
        (SKhPALPiGProvable.biimp_finAnd fun i ↦
          SKhPALPiGProvable.biimp_k
            (SKhPALPiGProvable.biimp_announce (SKhPALPiGProvable.biimp_refl (.var (ps i))) (ih i)))
    have hres := SKhPALPiGProvable.biimp_trans hkh (SKhPALPiGProvable.biimp_exFin hbody)
    change SKhPALPiGProvable P ((PALKhPiGenFormula.kh (.genTensor n m hn hk₁ hk₂ args)).biimp
      (PALKhPiGenFormula.ofPALKhPi (PALKhPiGenFormula.palExFin ps
        ((PALKhPiFormula.k (PALKhPiGenFormula.palGenTensorExpand (fun i ↦ .var (ps i)) m)).and
          (PALKhPiGenFormula.palFinAnd fun i ↦
            PALKhPiFormula.k (.announce (.var (ps i))
              (PALKhPiGenFormula.khToPALKhPi (args i))))))))
    rw [PALKhPiGenFormula.ofPALKhPi_palExFin]
    have hmap : PALKhPiGenFormula.ofPALKhPi
        ((PALKhPiFormula.k (PALKhPiGenFormula.palGenTensorExpand (fun i ↦ .var (ps i)) m)).and
          (PALKhPiGenFormula.palFinAnd fun i ↦
            PALKhPiFormula.k (.announce (.var (ps i))
              (PALKhPiGenFormula.khToPALKhPi (args i))))) =
        (PALKhPiGenFormula.k (PALKhPiGenFormula.genTensorExpand (fun i ↦ .var (ps i)) m)).and
          (PALKhPiGenFormula.finAnd fun i ↦
            PALKhPiGenFormula.k (PALKhPiGenFormula.announce (.var (ps i))
              (PALKhPiGenFormula.ofPALKhPi (PALKhPiGenFormula.khToPALKhPi (args i))))) := by
      change (PALKhPiGenFormula.k (PALKhPiGenFormula.ofPALKhPi
          (PALKhPiGenFormula.palGenTensorExpand (fun i ↦ .var (ps i)) m))).and
        (PALKhPiGenFormula.ofPALKhPi (PALKhPiGenFormula.palFinAnd fun i ↦
          PALKhPiFormula.k (.announce (.var (ps i))
            (PALKhPiGenFormula.khToPALKhPi (args i))))) = _
      rw [PALKhPiGenFormula.ofPALKhPi_palGenTensorExpand, PALKhPiGenFormula.ofPALKhPi_palFinAnd]
      rfl
    rw [hmap]
    exact hres

/-- Every $\mathbf{PALKh\Pi G}$-formula `φ` is provably equivalent in $\mathsf{S5KhPAL\Pi^+ G}$
to the embedding `ofPALKhPi (toPALKhPi φ)` of its $\mathbf{PALKh\Pi}$-translation. -/
theorem SKhPALPiGProvable.biimp_ofPALKhPi_toPALKhPi (φ : PALKhPiGenFormula P) :
    SKhPALPiGProvable P
      (φ.biimp (PALKhPiGenFormula.ofPALKhPi (PALKhPiGenFormula.toPALKhPi φ))) := by
  induction φ with
  | var _ | bot => exact biimp_refl _
  | and _ _ ih₁ ih₂ => exact biimp_and ih₁ ih₂
  | or _ _ ih₁ ih₂ => exact biimp_or ih₁ ih₂
  | imp _ _ ih₁ ih₂ => exact biimp_imp ih₁ ih₂
  | genTensor n m hn hk₁ hk₂ args ih =>
    have htrans := biimp_trans (.gt hn hk₁ hk₂ args) (biimp_genTensorExpand m ih)
    change SKhPALPiGProvable P ((PALKhPiGenFormula.genTensor n m hn hk₁ hk₂ args).biimp
      (PALKhPiGenFormula.ofPALKhPi (PALKhPiGenFormula.palGenTensorExpand
        (fun i ↦ PALKhPiGenFormula.toPALKhPi (args i)) m)))
    rw [PALKhPiGenFormula.ofPALKhPi_palGenTensorExpand]
    exact htrans
  | k _ ih => exact biimp_k ih
  | kh α => exact kh_biimp_ofPALKhPi_khToPALKhPi α
  | all p _ ih => exact biimp_all p ih
  | announce _ _ ih₁ ih₂ => exact biimp_announce ih₁ ih₂

/-- **Completeness of $\mathsf{S5KhPAL\Pi^+ G}$ (Section 5.1 Theorem)**: over infinite atom
vocabularies, every globally valid $\mathbf{PALKh\Pi G}$-formula is provable in
$\mathsf{S5KhPAL\Pi^+ G}$. -/
theorem SKhPALPiGProvable.complete {φ : PALKhPiGenFormula P} (hv : φ.Valid.{u, w}) :
    SKhPALPiGProvable P φ := by
  have hbi := biimp_ofPALKhPi_toPALKhPi φ
  have hv_tr : (PALKhPiGenFormula.toPALKhPi φ).Valid.{u, w} := fun M x ↦
    (PALKhPiGenFormula.satisfies_ofPALKhPi_iff M x _).mp
      ((PALKhPiGenFormula.satisfies_ofPALKhPi_toPALKhPi_iff M x φ).mpr (hv M x))
  have hprov_pal : SKhPALPiProvable P (PALKhPiGenFormula.toPALKhPi φ) :=
    SKhPALPiProvable.complete hv_tr
  have hprov_g := hprov_pal.to_skhPALPiG
  exact .mp hprov_g (.mp hbi (.taut fun b ↦ by
    simp only [genBiimp_def, PALKhPiGenFormula.evalProp_imp, PALKhPiGenFormula.evalProp_and]
    cases φ.evalProp b <;>
      cases (PALKhPiGenFormula.ofPALKhPi (PALKhPiGenFormula.toPALKhPi φ)).evalProp b <;> rfl))

/-- **Theorem (Section 5.1 Soundness and Completeness)**: over infinite atom vocabularies,
$\mathsf{S5KhPAL\Pi^+ G}$ is sound and complete over the class of all epistemic models. -/
theorem SKhPALPiGProvable.sound_and_complete (φ : PALKhPiGenFormula P) :
    SKhPALPiGProvable P φ ↔ φ.Valid.{u, w} :=
  ⟨fun h ↦ h.valid, fun hv ↦ SKhPALPiGProvable.complete hv⟩

/-- **Expressive Equivalence ($\mathbf{PALKh\Pi G} \equiv \mathbf{PALKh\Pi}$, Section 5.1)**:
over infinite atom vocabularies, $\mathbf{PALKh\Pi G}$ and $\mathbf{PALKh\Pi}$ are equally
expressive across all epistemic models. -/
theorem PALKhPiGenFormula.equallyExpressive_palKhPi :
    (∀ φ : PALKhPiGenFormula P, ∃ ψ : PALKhPiFormula P,
      ∀ (M : EpistemicModel.{u, w} P) (x : M.World), φ.Satisfies M x ↔ ψ.Satisfies M x) ∧
    (∀ ψ : PALKhPiFormula P, ∃ φ : PALKhPiGenFormula P,
      ∀ (M : EpistemicModel.{u, w} P) (x : M.World), ψ.Satisfies M x ↔ φ.Satisfies M x) :=
  ⟨fun φ ↦ ⟨PALKhPiGenFormula.toPALKhPi φ, fun M x ↦
      (PALKhPiGenFormula.satisfies_ofPALKhPi_toPALKhPi_iff M x φ).symm.trans
        (PALKhPiGenFormula.satisfies_ofPALKhPi_iff M x (PALKhPiGenFormula.toPALKhPi φ))⟩,
   fun ψ ↦ ⟨PALKhPiGenFormula.ofPALKhPi ψ, fun M x ↦
      (PALKhPiGenFormula.satisfies_ofPALKhPi_iff M x ψ).symm⟩⟩

end CompletenessG

end Papers.arxiv_2203_13970
