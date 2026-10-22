/-
# §0 The model

The core is written once, over a symmetric monoidal category `C` with three further pieces of
structure. An instance supplies these and nothing else; every system, the system category
`Sys C`, coPara over it and the security notions are defined over them.

| Structure | Needed for | Classical instance | Quantum instance |
|---|---|---|---|
| symmetric monoidal | state beside question; systems side by side | product of types | `⊗ᶜᵖ` |
| `Affine` | discarding a state when a run ends | marginalising | partial trace |
| `Register` | a program branching on a classical value | `bind` | measure, then sum (pinching) |
| `Accept` | how often a closed run says `true` | probability of `true` | diagonal entry |

**Deliberately absent.** No coproducts: `CPTPMap` has none, and `Register` is weaker. No
iteration: a converter's answer is a finite program, so the core never runs a loop. No copying:
the classical instance has it and a quantum one cannot.
-/
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.Basic.Real.Basic

universe v u

namespace AC

open CategoryTheory MonoidalCategory

/-! ## Discarding -/

/-- A monoidal category is **affine** when the unit is terminal: every object has exactly one map
to the unit, `discard`. It is how a run gets rid of a system's state once the run is over.
Classically this is marginalising, quantumly the partial trace. -/
class Affine (C : Type u) [Category.{v} C] [MonoidalCategory C] where
  /-- Forget an object: the unique map to the unit. -/
  discard : ∀ X : C, X ⟶ 𝟙_ C
  /-- The unit is terminal, so `discard` is the only map into it. -/
  discard_unique : ∀ {X : C} (f : X ⟶ 𝟙_ C), f = discard X

namespace Affine

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Affine C]

/-- Discarding is natural, for free: there is nothing else a map into the unit could be. -/
@[reassoc (attr := simp)]
theorem comp_discard {X Y : C} (f : X ⟶ Y) : f ≫ discard Y = discard X :=
  discard_unique _

@[simp]
theorem discard_unit : discard (𝟙_ C) = 𝟙 (𝟙_ C) :=
  (discard_unique (𝟙 _)).symm

end Affine

/-! ## Classical control -/

/-- A **register** for the classical type `X`: an object `obj` holding a value of `X`, the points
`point x` preparing each value, and `case`, which looks at the register and branches on its value.

`case` takes the register *between* a left context `L` and a right context `R`, and the branch sees
both contexts. That is what lets programs carry a state on one side and leftover data on the other
without ever crossing them, so every rearrangement the core performs is an associator (`AC/System/Prog.lean`).

Classically `case f g` is `bind`: run `f`, read the value, run `g` on it. Quantumly it is the
pinching sum `Σₓ gₓ ∘ (L ◁ (⟨x| · |x⟩ ▷ R)) ∘ f`, which is trace-preserving whenever `f` is. It is
**not** a coproduct — copairing through a measurement is not unique — and none of the laws below
asks it to be one. -/
class Register (C : Type u) [Category.{v} C] [MonoidalCategory C] (X : Type) where
  /-- The register. -/
  obj : C
  /-- Prepare the register holding `x`. -/
  point : X → (𝟙_ C ⟶ obj)
  /-- Look at the register, and branch on its value. -/
  case : ∀ {A L R D : C}, (A ⟶ L ⊗ (obj ⊗ R)) → (X → (L ⊗ R ⟶ D)) → (A ⟶ D)
  /-- β: a register known to hold `x` selects the `x` branch. -/
  case_point : ∀ {L R D : C} (x : X) (g : X → (L ⊗ R ⟶ D)),
    case (L ◁ ((λ_ R).inv ≫ (point x ▷ R))) g = g x
  /-- Anything done before looking can be done first. -/
  comp_case : ∀ {A' A L R D : C} (k : A' ⟶ A) (f : A ⟶ L ⊗ (obj ⊗ R)) (g : X → (L ⊗ R ⟶ D)),
    k ≫ case f g = case (k ≫ f) g
  /-- Anything done after every branch can be done after branching. -/
  case_comp : ∀ {A L R D D' : C} (f : A ⟶ L ⊗ (obj ⊗ R)) (g : X → (L ⊗ R ⟶ D)) (h : D ⟶ D'),
    case f g ≫ h = case f (fun x => g x ≫ h)
  /-- Work on the contexts can happen before looking or in every branch alike. -/
  case_context : ∀ {A L R L' R' D : C} (f : A ⟶ L ⊗ (obj ⊗ R)) (l : L ⟶ L') (r : R ⟶ R')
      (g : X → (L' ⊗ R' ⟶ D)),
    case (f ≫ tensorHom l (obj ◁ r)) g = case f (fun x => tensorHom l r ≫ g x)
  /-- A bystander on the left joins the left context. -/
  whiskerLeft_case : ∀ {A L R D : C} (E : C) (f : A ⟶ L ⊗ (obj ⊗ R)) (g : X → (L ⊗ R ⟶ D)),
    E ◁ case f g =
      case ((E ◁ f) ≫ (α_ E L (obj ⊗ R)).inv) (fun x => (α_ E L R).hom ≫ (E ◁ g x))
  /-- A bystander on the right joins the right context. -/
  case_whiskerRight : ∀ {A L R D : C} (E : C) (f : A ⟶ L ⊗ (obj ⊗ R)) (g : X → (L ⊗ R ⟶ D)),
    case f g ▷ E =
      case ((f ▷ E) ≫ (α_ L (obj ⊗ R) E).hom ≫ (L ◁ (α_ obj R E).hom))
        (fun x => (α_ L R E).inv ≫ (g x ▷ E))

namespace Register

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X : Type} [Register C X]

/-- The right context may be changed along an isomorphism, before looking or in every branch. -/
theorem case_iso_right {A L R R' D : C} (f : A ⟶ L ⊗ (obj X ⊗ R)) (e : R ≅ R')
    (g : X → (L ⊗ R ⟶ D)) :
    case f g = case (f ≫ (L ◁ (obj X ◁ e.hom))) (fun x => (L ◁ e.inv) ≫ g x) := by
  have h := case_context (X := X) f (𝟙 L) e.hom (fun x => (L ◁ e.inv) ≫ g x)
  simp only [id_tensorHom] at h
  rw [h]
  congr 1
  funext x
  simp

/-- The left context may be changed along an isomorphism, before looking or in every branch. -/
theorem case_iso_left {A L L' R D : C} (f : A ⟶ L ⊗ (obj X ⊗ R)) (e : L ≅ L')
    (g : X → (L ⊗ R ⟶ D)) :
    case f g = case (f ≫ (e.hom ▷ (obj X ⊗ R))) (fun x => (e.inv ▷ R) ≫ g x) := by
  have h := case_context (X := X) f e.hom (𝟙 R) (fun x => (e.inv ▷ R) ≫ g x)
  simp only [tensorHom_id, MonoidalCategory.whiskerLeft_id] at h
  rw [h]
  congr 1
  funext x
  simp

end Register

/-- The register for `X`, with the category explicit. -/
abbrev reg (C : Type u) [Category.{v} C] [MonoidalCategory C] (X : Type) [Register C X] : C :=
  Register.obj (C := C) X

/-! ## Acceptance -/

/-- How often a closed run says `true`. A closed run of a distinguisher is a preparation of a
`Bool` register; this reads off the probability of `true` in it. Classically, the probability of
`true`; quantumly, the diagonal entry at `true`. -/
class Accept (C : Type u) [Category.{v} C] [MonoidalCategory C] [Register C Bool] where
  /-- The probability that a verdict is `true`. -/
  prob : (𝟙_ C ⟶ reg C Bool) → ℝ
  prob_nonneg : ∀ p, 0 ≤ prob p
  prob_le_one : ∀ p, prob p ≤ 1

/-- A **model**: everything the core needs from an instance. -/
class Model (C : Type u) [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] extends
    Affine C, Register C Bool, Accept C

end AC
