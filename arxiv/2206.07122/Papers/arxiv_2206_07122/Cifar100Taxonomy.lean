module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Lucena, "Loss Functions for
   Classification using Structured Entropy", arXiv:2206.07122 (v1),
   https://arxiv.org/abs/2206.07122. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.EquivFin

import Mathlib.Tactic.FinCases

/-!
# CIFAR-100 Four-Level Taxonomy Carriers and Level Maps

Formalization of the explicit four-level CIFAR-100 taxonomy (100 fine classes, 20 superclasses,
8 categories, and 4 supercategories) and its surjective level maps from Section 4.1 and Appendix
A.4 Tables 6–8 of Brian Lucena, *"Loss Functions for
Classification using Structured Entropy"* (`arXiv:2206.07122v1`), proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- Taxonomy types, `Fin` equivalences, `Fintype` instances, and cardinalities:
  `Cifar100Supercategory`, `cifar100SupercategoryEquivFin`, `card_cifar100Supercategory`,
  `Cifar100Category`, `cifar100CategoryEquivFin`, `card_cifar100Category`,
  `Cifar100Superclass`, `cifar100SuperclassEquivFin`, `card_cifar100Superclass`,
  `Cifar100Class`, `cifar100ClassEquivFin`, `card_cifar100Class`.
- Hierarchy level maps and surjectivity: `classToSuperclass`, `superclassToCategory`,
  `categoryToSupercategory`, `classToCategory`, `classToSupercategory`,
  `classToSuperclass_surjective`, `superclassToCategory_surjective`,
  `categoryToSupercategory_surjective`, `classToCategory_surjective`,
  `classToSupercategory_surjective`.
- Five-class superclass fiber parametrization: `superclassClassAt`,
  `classToSuperclass_superclassClassAt`, `superclassClassAt_eq_of_classToSuperclass_eq`,
  `superclassClassAt_injective`.

## Source correspondence

Corresponds to Appendix A.4 Tables 6–8 and Section 4.1 of `arXiv:2206.07122v1`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2206_07122

/-! ### 1. Exact CIFAR-100 Four-Level Taxonomy Carriers and Maps -/

/-- The 4 CIFAR-100 supercategories. -/
inductive Cifar100Supercategory : Type
  | animals
  | plants
  | objects
  | landscape
  deriving DecidableEq

/-- Equivalence between `Cifar100Supercategory` and `Fin 4`. -/
def cifar100SupercategoryEquivFin : Cifar100Supercategory ≃ Fin 4 where
  toFun
    | .animals => 0
    | .plants => 1
    | .objects => 2
    | .landscape => 3
  invFun i := match i.1 with
    | 0 => .animals
    | 1 => .plants
    | 2 => .objects
    | _ => .landscape
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- `Fintype` instance on `Cifar100Supercategory`. -/
instance instFintypeCifar100Supercategory : Fintype Cifar100Supercategory :=
  Fintype.ofEquiv (Fin 4) cifar100SupercategoryEquivFin.symm

/-- There are 4 CIFAR-100 supercategories. -/
@[simp]
theorem card_cifar100Supercategory : Fintype.card Cifar100Supercategory = 4 := by
  rw [Fintype.card_congr cifar100SupercategoryEquivFin, Fintype.card_fin]

/-- The 8 CIFAR-100 categories. -/
inductive Cifar100Category : Type
  | animalsWater
  | animalsMammals
  | animalsHuman
  | animalsOther
  | plants
  | objectsVehicle
  | objectsOther
  | landscape
  deriving DecidableEq

/-- Equivalence between `Cifar100Category` and `Fin 8`. -/
def cifar100CategoryEquivFin : Cifar100Category ≃ Fin 8 where
  toFun
    | .animalsWater => 0
    | .animalsMammals => 1
    | .animalsHuman => 2
    | .animalsOther => 3
    | .plants => 4
    | .objectsVehicle => 5
    | .objectsOther => 6
    | .landscape => 7
  invFun i := match i.1 with
    | 0 => .animalsWater
    | 1 => .animalsMammals
    | 2 => .animalsHuman
    | 3 => .animalsOther
    | 4 => .plants
    | 5 => .objectsVehicle
    | 6 => .objectsOther
    | _ => .landscape
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- `Fintype` instance on `Cifar100Category`. -/
instance instFintypeCifar100Category : Fintype Cifar100Category :=
  Fintype.ofEquiv (Fin 8) cifar100CategoryEquivFin.symm

/-- There are 8 CIFAR-100 categories. -/
@[simp]
theorem card_cifar100Category : Fintype.card Cifar100Category = 8 := by
  rw [Fintype.card_congr cifar100CategoryEquivFin, Fintype.card_fin]

/-- The 20 CIFAR-100 superclasses. -/
inductive Cifar100Superclass : Type
  | aquaticMammals
  | fish
  | flowers
  | foodContainers
  | fruitAndVegetables
  | householdElectricalDevices
  | householdFurniture
  | insects
  | largeCarnivores
  | largeManMadeOutdoorThing
  | largeNaturalOutdoorScenes
  | largeOmnivoresAndHerbivore
  | mediumSizedMammals
  | nonInsectInvertebrates
  | people
  | reptiles
  | smallMammals
  | trees
  | vehicles1
  | vehicles2
  deriving DecidableEq

/-- Equivalence between `Cifar100Superclass` and `Fin 20`. -/
def cifar100SuperclassEquivFin : Cifar100Superclass ≃ Fin 20 where
  toFun
    | .aquaticMammals => 0
    | .fish => 1
    | .flowers => 2
    | .foodContainers => 3
    | .fruitAndVegetables => 4
    | .householdElectricalDevices => 5
    | .householdFurniture => 6
    | .insects => 7
    | .largeCarnivores => 8
    | .largeManMadeOutdoorThing => 9
    | .largeNaturalOutdoorScenes => 10
    | .largeOmnivoresAndHerbivore => 11
    | .mediumSizedMammals => 12
    | .nonInsectInvertebrates => 13
    | .people => 14
    | .reptiles => 15
    | .smallMammals => 16
    | .trees => 17
    | .vehicles1 => 18
    | .vehicles2 => 19
  invFun i := match i.1 with
    | 0 => .aquaticMammals
    | 1 => .fish
    | 2 => .flowers
    | 3 => .foodContainers
    | 4 => .fruitAndVegetables
    | 5 => .householdElectricalDevices
    | 6 => .householdFurniture
    | 7 => .insects
    | 8 => .largeCarnivores
    | 9 => .largeManMadeOutdoorThing
    | 10 => .largeNaturalOutdoorScenes
    | 11 => .largeOmnivoresAndHerbivore
    | 12 => .mediumSizedMammals
    | 13 => .nonInsectInvertebrates
    | 14 => .people
    | 15 => .reptiles
    | 16 => .smallMammals
    | 17 => .trees
    | 18 => .vehicles1
    | _ => .vehicles2
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- `Fintype` instance on `Cifar100Superclass`. -/
instance instFintypeCifar100Superclass : Fintype Cifar100Superclass :=
  Fintype.ofEquiv (Fin 20) cifar100SuperclassEquivFin.symm

/-- There are 20 CIFAR-100 superclasses. -/
@[simp]
theorem card_cifar100Superclass : Fintype.card Cifar100Superclass = 20 := by
  rw [Fintype.card_congr cifar100SuperclassEquivFin, Fintype.card_fin]

/-- The 100 CIFAR-100 fine classes. -/
inductive Cifar100Class : Type
  | beaver | dolphin | otter | seal | whale
  | aquariumFish | flatfish | ray | shark | trout
  | orchids | poppies | roses | sunflowers | tulips
  | bottles | bowls | cans | cups | plates
  | apples | mushrooms | oranges | pears | sweetPeppers
  | clock | computerKeyboard | lamp | telephone | television
  | bed | chair | couch | table | wardrobe
  | bee | beetle | butterfly | caterpillar | cockroach
  | bear | leopard | lion | tiger | wolf
  | bridge | castle | house | road | skyscraper
  | cloud | forest | mountain | plain | sea
  | camel | cattle | chimpanzee | elephant | kangaroo
  | fox | porcupine | possum | raccoon | skunk
  | crab | lobster | snail | spider | worm
  | baby | boy | girl | man | woman
  | crocodile | dinosaur | lizard | snake | turtle
  | hamster | mouse | rabbit | shrew | squirrel
  | maple | oak | palm | pine | willow
  | bicycle | bus | motorcycle | pickupTruck | train
  | lawnMower | rocket | streetcar | tank | tractor
  deriving DecidableEq, Nonempty

/-- Equivalence between `Cifar100Class` and `Fin 100`. -/
def cifar100ClassEquivFin : Cifar100Class ≃ Fin 100 where
  toFun
    | .beaver => 0 | .dolphin => 1 | .otter => 2 | .seal => 3 | .whale => 4
    | .aquariumFish => 5 | .flatfish => 6 | .ray => 7 | .shark => 8 | .trout => 9
    | .orchids => 10 | .poppies => 11 | .roses => 12 | .sunflowers => 13 | .tulips => 14
    | .bottles => 15 | .bowls => 16 | .cans => 17 | .cups => 18 | .plates => 19
    | .apples => 20 | .mushrooms => 21 | .oranges => 22 | .pears => 23 | .sweetPeppers => 24
    | .clock => 25 | .computerKeyboard => 26 | .lamp => 27 | .telephone => 28 | .television => 29
    | .bed => 30 | .chair => 31 | .couch => 32 | .table => 33 | .wardrobe => 34
    | .bee => 35 | .beetle => 36 | .butterfly => 37 | .caterpillar => 38 | .cockroach => 39
    | .bear => 40 | .leopard => 41 | .lion => 42 | .tiger => 43 | .wolf => 44
    | .bridge => 45 | .castle => 46 | .house => 47 | .road => 48 | .skyscraper => 49
    | .cloud => 50 | .forest => 51 | .mountain => 52 | .plain => 53 | .sea => 54
    | .camel => 55 | .cattle => 56 | .chimpanzee => 57 | .elephant => 58 | .kangaroo => 59
    | .fox => 60 | .porcupine => 61 | .possum => 62 | .raccoon => 63 | .skunk => 64
    | .crab => 65 | .lobster => 66 | .snail => 67 | .spider => 68 | .worm => 69
    | .baby => 70 | .boy => 71 | .girl => 72 | .man => 73 | .woman => 74
    | .crocodile => 75 | .dinosaur => 76 | .lizard => 77 | .snake => 78 | .turtle => 79
    | .hamster => 80 | .mouse => 81 | .rabbit => 82 | .shrew => 83 | .squirrel => 84
    | .maple => 85 | .oak => 86 | .palm => 87 | .pine => 88 | .willow => 89
    | .bicycle => 90 | .bus => 91 | .motorcycle => 92 | .pickupTruck => 93 | .train => 94
    | .lawnMower => 95 | .rocket => 96 | .streetcar => 97 | .tank => 98 | .tractor => 99
  invFun i := match i.1 with
    | 0 => .beaver | 1 => .dolphin | 2 => .otter | 3 => .seal | 4 => .whale
    | 5 => .aquariumFish | 6 => .flatfish | 7 => .ray | 8 => .shark | 9 => .trout
    | 10 => .orchids | 11 => .poppies | 12 => .roses | 13 => .sunflowers | 14 => .tulips
    | 15 => .bottles | 16 => .bowls | 17 => .cans | 18 => .cups | 19 => .plates
    | 20 => .apples | 21 => .mushrooms | 22 => .oranges | 23 => .pears | 24 => .sweetPeppers
    | 25 => .clock | 26 => .computerKeyboard | 27 => .lamp | 28 => .telephone | 29 => .television
    | 30 => .bed | 31 => .chair | 32 => .couch | 33 => .table | 34 => .wardrobe
    | 35 => .bee | 36 => .beetle | 37 => .butterfly | 38 => .caterpillar | 39 => .cockroach
    | 40 => .bear | 41 => .leopard | 42 => .lion | 43 => .tiger | 44 => .wolf
    | 45 => .bridge | 46 => .castle | 47 => .house | 48 => .road | 49 => .skyscraper
    | 50 => .cloud | 51 => .forest | 52 => .mountain | 53 => .plain | 54 => .sea
    | 55 => .camel | 56 => .cattle | 57 => .chimpanzee | 58 => .elephant | 59 => .kangaroo
    | 60 => .fox | 61 => .porcupine | 62 => .possum | 63 => .raccoon | 64 => .skunk
    | 65 => .crab | 66 => .lobster | 67 => .snail | 68 => .spider | 69 => .worm
    | 70 => .baby | 71 => .boy | 72 => .girl | 73 => .man | 74 => .woman
    | 75 => .crocodile | 76 => .dinosaur | 77 => .lizard | 78 => .snake | 79 => .turtle
    | 80 => .hamster | 81 => .mouse | 82 => .rabbit | 83 => .shrew | 84 => .squirrel
    | 85 => .maple | 86 => .oak | 87 => .palm | 88 => .pine | 89 => .willow
    | 90 => .bicycle | 91 => .bus | 92 => .motorcycle | 93 => .pickupTruck | 94 => .train
    | 95 => .lawnMower | 96 => .rocket | 97 => .streetcar | 98 => .tank | _ => .tractor
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- `Fintype` instance on `Cifar100Class`. -/
instance instFintypeCifar100Class : Fintype Cifar100Class :=
  Fintype.ofEquiv (Fin 100) cifar100ClassEquivFin.symm

/-- There are 100 CIFAR-100 fine classes. -/
@[simp]
theorem card_cifar100Class : Fintype.card Cifar100Class = 100 := by
  rw [Fintype.card_congr cifar100ClassEquivFin, Fintype.card_fin]

/-- Map from each of the 100 CIFAR-100 classes to its superclass. -/
def classToSuperclass : Cifar100Class → Cifar100Superclass
  | .beaver | .dolphin | .otter | .seal | .whale => .aquaticMammals
  | .aquariumFish | .flatfish | .ray | .shark | .trout => .fish
  | .orchids | .poppies | .roses | .sunflowers | .tulips => .flowers
  | .bottles | .bowls | .cans | .cups | .plates => .foodContainers
  | .apples | .mushrooms | .oranges | .pears | .sweetPeppers => .fruitAndVegetables
  | .clock | .computerKeyboard | .lamp | .telephone | .television => .householdElectricalDevices
  | .bed | .chair | .couch | .table | .wardrobe => .householdFurniture
  | .bee | .beetle | .butterfly | .caterpillar | .cockroach => .insects
  | .bear | .leopard | .lion | .tiger | .wolf => .largeCarnivores
  | .bridge | .castle | .house | .road | .skyscraper => .largeManMadeOutdoorThing
  | .cloud | .forest | .mountain | .plain | .sea => .largeNaturalOutdoorScenes
  | .camel | .cattle | .chimpanzee | .elephant | .kangaroo => .largeOmnivoresAndHerbivore
  | .fox | .porcupine | .possum | .raccoon | .skunk => .mediumSizedMammals
  | .crab | .lobster | .snail | .spider | .worm => .nonInsectInvertebrates
  | .baby | .boy | .girl | .man | .woman => .people
  | .crocodile | .dinosaur | .lizard | .snake | .turtle => .reptiles
  | .hamster | .mouse | .rabbit | .shrew | .squirrel => .smallMammals
  | .maple | .oak | .palm | .pine | .willow => .trees
  | .bicycle | .bus | .motorcycle | .pickupTruck | .train => .vehicles1
  | .lawnMower | .rocket | .streetcar | .tank | .tractor => .vehicles2

/-- Map from each of the 20 CIFAR-100 superclasses to its category. -/
def superclassToCategory : Cifar100Superclass → Cifar100Category
  | .aquaticMammals => .animalsWater
  | .fish => .animalsWater
  | .flowers => .plants
  | .foodContainers => .objectsOther
  | .fruitAndVegetables => .plants
  | .householdElectricalDevices => .objectsOther
  | .householdFurniture => .objectsOther
  | .insects => .animalsOther
  | .largeCarnivores => .animalsMammals
  | .largeManMadeOutdoorThing => .landscape
  | .largeNaturalOutdoorScenes => .landscape
  | .largeOmnivoresAndHerbivore => .animalsMammals
  | .mediumSizedMammals => .animalsMammals
  | .nonInsectInvertebrates => .animalsOther
  | .people => .animalsHuman
  | .reptiles => .animalsOther
  | .smallMammals => .animalsMammals
  | .trees => .plants
  | .vehicles1 => .objectsVehicle
  | .vehicles2 => .objectsVehicle

/-- Map from each of the 8 CIFAR-100 categories to its supercategory. -/
def categoryToSupercategory : Cifar100Category → Cifar100Supercategory
  | .animalsWater => .animals
  | .animalsMammals => .animals
  | .animalsHuman => .animals
  | .animalsOther => .animals
  | .plants => .plants
  | .objectsVehicle => .objects
  | .objectsOther => .objects
  | .landscape => .landscape

/-- Composite map from a CIFAR-100 class to its category. -/
def classToCategory (y : Cifar100Class) : Cifar100Category :=
  superclassToCategory (classToSuperclass y)

/-- Composite map from a CIFAR-100 class to its supercategory. -/
def classToSupercategory (y : Cifar100Class) : Cifar100Supercategory :=
  categoryToSupercategory (classToCategory y)

/-- Definitional unfolding of `classToCategory`. -/
lemma classToCategory_def (y : Cifar100Class) :
    classToCategory y = superclassToCategory (classToSuperclass y) := rfl

/-- Definitional unfolding of `classToSupercategory`. -/
lemma classToSupercategory_def (y : Cifar100Class) :
    classToSupercategory y = categoryToSupercategory (classToCategory y) := rfl

/-- `classToSuperclass` is surjective onto the 20 superclasses. -/
theorem classToSuperclass_surjective : Function.Surjective classToSuperclass := by
  intro s
  cases s
  · exact ⟨.beaver, rfl⟩
  · exact ⟨.aquariumFish, rfl⟩
  · exact ⟨.orchids, rfl⟩
  · exact ⟨.bottles, rfl⟩
  · exact ⟨.apples, rfl⟩
  · exact ⟨.clock, rfl⟩
  · exact ⟨.bed, rfl⟩
  · exact ⟨.bee, rfl⟩
  · exact ⟨.bear, rfl⟩
  · exact ⟨.bridge, rfl⟩
  · exact ⟨.cloud, rfl⟩
  · exact ⟨.camel, rfl⟩
  · exact ⟨.fox, rfl⟩
  · exact ⟨.crab, rfl⟩
  · exact ⟨.baby, rfl⟩
  · exact ⟨.crocodile, rfl⟩
  · exact ⟨.hamster, rfl⟩
  · exact ⟨.maple, rfl⟩
  · exact ⟨.bicycle, rfl⟩
  · exact ⟨.lawnMower, rfl⟩

/-- `superclassToCategory` is surjective onto the 8 categories. -/
theorem superclassToCategory_surjective : Function.Surjective superclassToCategory := by
  intro c
  cases c
  · exact ⟨.aquaticMammals, rfl⟩
  · exact ⟨.largeCarnivores, rfl⟩
  · exact ⟨.people, rfl⟩
  · exact ⟨.insects, rfl⟩
  · exact ⟨.flowers, rfl⟩
  · exact ⟨.vehicles1, rfl⟩
  · exact ⟨.foodContainers, rfl⟩
  · exact ⟨.largeManMadeOutdoorThing, rfl⟩

/-- `categoryToSupercategory` is surjective onto the 4 supercategories. -/
theorem categoryToSupercategory_surjective : Function.Surjective categoryToSupercategory := by
  intro sc
  cases sc
  · exact ⟨.animalsWater, rfl⟩
  · exact ⟨.plants, rfl⟩
  · exact ⟨.objectsVehicle, rfl⟩
  · exact ⟨.landscape, rfl⟩

/-- `classToCategory` is surjective onto the 8 categories. -/
theorem classToCategory_surjective : Function.Surjective classToCategory :=
  superclassToCategory_surjective.comp classToSuperclass_surjective

/-- `classToSupercategory` is surjective onto the 4 supercategories. -/
theorem classToSupercategory_surjective : Function.Surjective classToSupercategory :=
  categoryToSupercategory_surjective.comp classToCategory_surjective

/-! ### 2. Exact Five-Class Fibers of Superclasses -/

/-- The `k`-th fine class (`k : Fin 5`) belonging to CIFAR-100 superclass `s`. -/
def superclassClassAt (s : Cifar100Superclass) (k : Fin 5) : Cifar100Class :=
  cifar100ClassEquivFin.symm ⟨5 * (cifar100SuperclassEquivFin s).1 + k.1, by omega⟩

/-- Every enumerated class `superclassClassAt s k` maps back to superclass `s`. -/
theorem classToSuperclass_superclassClassAt (s : Cifar100Superclass) (k : Fin 5) :
    classToSuperclass (superclassClassAt s k) = s := by
  cases s <;> fin_cases k <;> rfl

/-- Every CIFAR-100 class appears at some index `k : Fin 5` in its superclass fiber. -/
theorem superclassClassAt_eq_of_classToSuperclass_eq (y : Cifar100Class) :
    ∃ k : Fin 5, y = superclassClassAt (classToSuperclass y) k := by
  cases y
  all_goals
    first
    | exact ⟨0, rfl⟩
    | exact ⟨1, rfl⟩
    | exact ⟨2, rfl⟩
    | exact ⟨3, rfl⟩
    | exact ⟨4, rfl⟩

/-- The 5-class enumeration `superclassClassAt s` is injective for every superclass `s`. -/
theorem superclassClassAt_injective (s : Cifar100Superclass) :
    Function.Injective (superclassClassAt s) := by
  intro k₁ k₂ h
  have hfin := congrArg (fun c ↦ (cifar100ClassEquivFin c).1) h
  dsimp [superclassClassAt] at hfin
  rw [cifar100ClassEquivFin.apply_symm_apply, cifar100ClassEquivFin.apply_symm_apply] at hfin
  change 5 * (cifar100SuperclassEquivFin s).1 + k₁.1 =
    5 * (cifar100SuperclassEquivFin s).1 + k₂.1 at hfin
  ext
  omega

/-! ### 3. Evaluation Lemmas for Illustrative Classes (`maple`, `oak`, `trout`) -/

/-- `"maple"` belongs to the `trees` superclass. -/
@[simp]
lemma classToSuperclass_maple : classToSuperclass .maple = .trees := rfl

/-- `"oak"` belongs to the `trees` superclass. -/
@[simp]
lemma classToSuperclass_oak : classToSuperclass .oak = .trees := rfl

/-- `"trout"` belongs to the `fish` superclass. -/
@[simp]
lemma classToSuperclass_trout : classToSuperclass .trout = .fish := rfl

/-- `"maple"` belongs to the `plants` category. -/
@[simp]
lemma classToCategory_maple : classToCategory .maple = .plants := rfl

/-- `"oak"` belongs to the `plants` category. -/
@[simp]
lemma classToCategory_oak : classToCategory .oak = .plants := rfl

/-- `"trout"` belongs to the `animalsWater` category. -/
@[simp]
lemma classToCategory_trout : classToCategory .trout = .animalsWater := rfl

/-- `"maple"` belongs to the `plants` supercategory. -/
@[simp]
lemma classToSupercategory_maple : classToSupercategory .maple = .plants := rfl

/-- `"oak"` belongs to the `plants` supercategory. -/
@[simp]
lemma classToSupercategory_oak : classToSupercategory .oak = .plants := rfl

/-- `"trout"` belongs to the `animals` supercategory. -/
@[simp]
lemma classToSupercategory_trout : classToSupercategory .trout = .animals := rfl

end Papers.arxiv_2206_07122
