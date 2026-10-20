/-
# §4 coPara: where the adversary lives

Let `𝒞` be a symmetric monoidal category acting on itself by its tensor, and `S` a class of
**admissible** morphisms of `𝒞` (Def 4.1) — closed under identities, composition, whiskering, and
containing the structural isomorphisms. `coPara_S(𝒞)` is the bicategory

| | |
|---|---|
| 0-cells | objects of `𝒞` |
| 1-cells `X ⟶ Y` | pairs `(M, f : X ⟶ Y ⊗ M)`; `M` is the **coparameter** |
| identity | `(𝟙, ρ⁻¹)` |
| composition | `(M, f) ≫ (N, g) = (N ⊗ M, f ≫ (g ▷ M) ≫ α)` |
| 2-cells `(M, f) ⟶ (M', f')` | admissible `r : M ⟶ M'` with `f ≫ (Y ◁ r) = f'` |

For AC, `𝒞` is `Sys C` (taken up to `≈`, `AC/Quotient.lean`): a 1-cell `∅ ⟶ H` is a resource with
honest interface `H` and adversarial interface `M`, and a 2-cell is a **simulator** — a system on the
adversarial interfaces alone. Unlike Para's parameter, the coparameter is visible: a distinguisher
sees it. `S` says which simulators are allowed (`⊤`: all; or e.g. the efficient ones).

This is the dual of the construction `C(x: jΣ)` of Hermida–Tennent (*Monoidal indeterminates and
categories of possible worlds*, ENTCS 249, 2009, §2.2), with `Σ` the wide subcategory `S`.

The file gives the bicategory (`CoPara.instBicategory`), the embedding of `𝒞`, blocking
(`Cell.block`), and **ε-2-cells**: 2-cells whose equation holds only up to a distinguisher-indexed
error.
-/
import Mathlib.CategoryTheory.Bicategory.Basic
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
import Mathlib.CategoryTheory.MorphismProperty.Composition
import Mathlib.Basic.Real.Basic

universe v u

set_option linter.unusedSectionVars false

namespace AC

open CategoryTheory MonoidalCategory

variable {𝒞 : Type u} [Category.{v} 𝒞] [MonoidalCategory 𝒞]

/-- **Admissible morphisms** (Def 4.1): a wide monoidal subcategory of `𝒞`. These are the allowed
2-cells of coPara — for AC, the allowed simulators. -/
class Admissible (S : MorphismProperty 𝒞) : Prop extends S.IsMultiplicative where
  whiskerLeft_mem : ∀ (X : 𝒞) {Y Z : 𝒞} (f : Y ⟶ Z), S f → S (X ◁ f)
  whiskerRight_mem : ∀ {X Y : 𝒞} (f : X ⟶ Y) (Z : 𝒞), S f → S (f ▷ Z)
  associator_hom_mem : ∀ X Y Z : 𝒞, S (α_ X Y Z).hom
  associator_inv_mem : ∀ X Y Z : 𝒞, S (α_ X Y Z).inv
  leftUnitor_hom_mem : ∀ X : 𝒞, S (λ_ X).hom
  leftUnitor_inv_mem : ∀ X : 𝒞, S (λ_ X).inv
  rightUnitor_hom_mem : ∀ X : 𝒞, S (ρ_ X).hom
  rightUnitor_inv_mem : ∀ X : 𝒞, S (ρ_ X).inv

/-- Every morphism is admissible. -/
instance : Admissible (⊤ : MorphismProperty 𝒞) where
  whiskerLeft_mem _ _ _ _ _ := trivial
  whiskerRight_mem _ _ _ := trivial
  associator_hom_mem _ _ _ := trivial
  associator_inv_mem _ _ _ := trivial
  leftUnitor_hom_mem _ := trivial
  leftUnitor_inv_mem _ := trivial
  rightUnitor_hom_mem _ := trivial
  rightUnitor_inv_mem _ := trivial

variable (S : MorphismProperty 𝒞)

/-- The 0-cells of `coPara_S(𝒞)`: the objects of `𝒞`. -/
structure CoPara (S : MorphismProperty 𝒞) where
  of ::
  /-- The underlying object. -/
  as : 𝒞

namespace CoPara

variable {S}

/-- A **1-cell** `X ⟶ Y` (Def 4.2): a morphism with an extra output, the coparameter. -/
structure Hom (X Y : CoPara S) where
  /-- The coparameter. -/
  M : 𝒞
  /-- The morphism, with the coparameter as an extra output on the right. -/
  f : X.as ⟶ Y.as ⊗ M

variable {X Y Z W : CoPara S}

/-- The identity 1-cell: no coparameter. -/
def id (X : CoPara S) : Hom X X := ⟨𝟙_ 𝒞, (ρ_ X.as).inv⟩

/-- Composition of 1-cells: the coparameters accumulate. -/
def comp (F : Hom X Y) (G : Hom Y Z) : Hom X Z :=
  ⟨G.M ⊗ F.M, F.f ≫ G.f ▷ F.M ≫ (α_ Z.as G.M F.M).hom⟩

instance : CategoryStruct (CoPara S) where
  Hom := Hom
  id := id
  comp := comp

variable [Admissible S]

/-- A **2-cell** `F ⟶ G` (Def 4.2): an admissible morphism of coparameters turning `F` into `G`. -/
@[ext] structure Cell (F G : X ⟶ Y) where
  /-- The morphism of coparameters — for AC, the simulator. -/
  r : F.M ⟶ G.M
  mem : S r
  comm : F.f ≫ Y.as ◁ r = G.f

/-- The 2-cells between two 1-cells form a category. -/
instance homCategory (X Y : CoPara S) : Category (X ⟶ Y) where
  Hom := Cell
  id F := ⟨𝟙 F.M, S.id_mem _, by simp⟩
  comp c d := ⟨c.r ≫ d.r, S.comp_mem _ _ c.mem d.mem, by
    rw [MonoidalCategory.whiskerLeft_comp, ← Category.assoc, c.comm, d.comm]⟩

@[simp] theorem id_r (F : X ⟶ Y) : Cell.r (𝟙 F : F ⟶ F) = 𝟙 F.M := rfl

@[simp] theorem comp_r {F G H : X ⟶ Y} (c : F ⟶ G) (d : G ⟶ H) :
    Cell.r (c ≫ d) = c.r ≫ d.r := rfl

@[ext] theorem hom_ext {F G : X ⟶ Y} {c d : F ⟶ G} (h : c.r = d.r) : c = d := Cell.ext h

@[simp] theorem id_M (X : CoPara S) : Hom.M (𝟙 X) = 𝟙_ 𝒞 := rfl
@[simp] theorem id_f (X : CoPara S) : Hom.f (𝟙 X) = (ρ_ X.as).inv := rfl
@[simp] theorem comp_M (F : X ⟶ Y) (G : Y ⟶ Z) : (F ≫ G).M = G.M ⊗ F.M := rfl
@[simp] theorem comp_f (F : X ⟶ Y) (G : Y ⟶ Z) :
    (F ≫ G).f = F.f ≫ G.f ▷ F.M ≫ (α_ Z.as G.M F.M).hom := rfl

/-- `F ◁ c`: whiskering a 2-cell by a 1-cell on the left. -/
def whiskerLeft (F : X ⟶ Y) {G G' : Y ⟶ Z} (c : G ⟶ G') : F ≫ G ⟶ F ≫ G' :=
  ⟨c.r ▷ F.M, Admissible.whiskerRight_mem _ _ c.mem, by
    simp only [comp_f, comp_M, Category.assoc, ← c.comm]
    monoidal⟩

/-- `c ▷ G`: whiskering a 2-cell by a 1-cell on the right. -/
def whiskerRight {F F' : X ⟶ Y} (c : F ⟶ F') (G : Y ⟶ Z) : F ≫ G ⟶ F' ≫ G :=
  ⟨G.M ◁ c.r, Admissible.whiskerLeft_mem _ _ c.mem, by
    simp only [comp_f, comp_M, Category.assoc, ← c.comm]
    rw [whisker_exchange_assoc]
    monoidal⟩

/-- An isomorphism of 1-cells given by a structural isomorphism of coparameters. -/
def isoOfComm {F G : X ⟶ Y} (e : F.M ≅ G.M) (he : S e.hom) (he' : S e.inv)
    (h : F.f ≫ Y.as ◁ e.hom = G.f) : F ≅ G where
  hom := ⟨e.hom, he, h⟩
  inv := ⟨e.inv, he', by rw [← h]; simp⟩
  hom_inv_id := hom_ext (by simp)
  inv_hom_id := hom_ext (by simp)

/-- **coPara is a bicategory** (Hermida–Tennent §2.2, dualised). Its structural 2-cells are the
structural isomorphisms of `𝒞` on the coparameters, and its coherence laws are those of `𝒞`. -/
instance instBicategory : Bicategory (CoPara S) where
  homCategory := homCategory
  whiskerLeft := whiskerLeft
  whiskerRight := whiskerRight
  associator F G H := isoOfComm (α_ H.M G.M F.M).symm
    (Admissible.associator_inv_mem _ _ _) (Admissible.associator_hom_mem _ _ _)
    (by simp only [comp_f, comp_M, Category.assoc, Iso.symm_hom]; monoidal)
  leftUnitor F := isoOfComm (ρ_ F.M) (Admissible.rightUnitor_hom_mem _)
    (Admissible.rightUnitor_inv_mem _) (by simp only [comp_f, comp_M, id_f, id_M]; monoidal)
  rightUnitor F := isoOfComm (λ_ F.M) (Admissible.leftUnitor_hom_mem _)
    (Admissible.leftUnitor_inv_mem _) (by simp only [comp_f, comp_M, id_f, id_M]; monoidal)
  whiskerLeft_id F G := hom_ext (by simp [whiskerLeft])
  whiskerLeft_comp F _ _ _ c d := hom_ext (by simp [whiskerLeft])
  id_whiskerLeft c := hom_ext (by simp [whiskerLeft, isoOfComm])
  comp_whiskerLeft F G _ _ c := hom_ext (by simp [whiskerLeft, isoOfComm])
  id_whiskerRight F G := hom_ext (by simp [whiskerRight])
  comp_whiskerRight c d G := hom_ext (by simp [whiskerRight])
  whiskerRight_id c := hom_ext (by simp [whiskerRight, isoOfComm])
  whiskerRight_comp c G H := hom_ext (by simp [whiskerRight, isoOfComm])
  whisker_assoc F _ _ c H := hom_ext (by simp [whiskerLeft, whiskerRight, isoOfComm])
  whisker_exchange c d := hom_ext (by simp [whiskerLeft, whiskerRight, whisker_exchange])
  pentagon F G H K := hom_ext (by simp [whiskerLeft, whiskerRight, isoOfComm])
  triangle F G := hom_ext (by simp [whiskerLeft, whiskerRight, isoOfComm])

/-- The embedding of `𝒞` (Def 4.3): a morphism with no coparameter. -/
def ofHom {A B : 𝒞} (π : A ⟶ B) : of (S := S) A ⟶ of B := ⟨𝟙_ 𝒞, π ≫ (ρ_ B).inv⟩

/-- Act on the output by a morphism of `𝒞`, keeping the coparameter. -/
def Hom.postcomp (F : X ⟶ Y) {B : 𝒞} (π : Y.as ⟶ B) : X ⟶ of B := ⟨F.M, F.f ≫ π ▷ F.M⟩

/-- **Acting by the embedding is acting on the output**, up to the unitor of the coparameter. -/
def compOfHomIso {A B : 𝒞} (F : X ⟶ of A) (π : A ⟶ B) :
    F ≫ ofHom π ≅ F.postcomp π :=
  isoOfComm (λ_ F.M) (Admissible.leftUnitor_hom_mem _) (Admissible.leftUnitor_inv_mem _)
    (by simp only [comp_f, comp_M, ofHom, Hom.postcomp]; monoidal)

/-- Reparametrise: act on the coparameter by a morphism of `𝒞`. -/
def Hom.reparam (F : X ⟶ Y) {M' : 𝒞} (r : F.M ⟶ M') : X ⟶ Y := ⟨M', F.f ≫ Y.as ◁ r⟩

/-- The tautological 2-cell into a reparametrisation. -/
def Cell.toReparam (F : X ⟶ Y) {M' : 𝒞} (r : F.M ⟶ M') (hr : S r) : F ⟶ F.reparam r :=
  ⟨r, hr, rfl⟩

/-- **Blocking is invariant under 2-cells** (the well-definedness argument of Hermida–Tennent,
Thm 2.7, dualised). If blocking the coparameters by `βF`, `βG` is natural along a 2-cell `c`, then
`F` and `G` agree once their coparameters are blocked. For AC: a perfect simulator that commutes
with blocking turns security into availability. -/
theorem Cell.block {F G : X ⟶ Y} (c : F ⟶ G) {B : 𝒞} (βF : F.M ⟶ B) (βG : G.M ⟶ B)
    (h : c.r ≫ βG = βF) : F.f ≫ Y.as ◁ βF = G.f ≫ Y.as ◁ βG := by
  rw [← c.comm, ← h, MonoidalCategory.whiskerLeft_comp, Category.assoc]

end CoPara

/-! ## ε-2-cells -/

/-- An **observational** monoidal category: a verdict object, and the probability that a closed
verdict says yes. For AC, `obs` of `Sys C` (Def 3.1). -/
class Observational (𝒞 : Type u) [Category.{v} 𝒞] [MonoidalCategory 𝒞] where
  /-- The verdict object. -/
  V : 𝒞
  /-- The probability of acceptance. -/
  obs : (𝟙_ 𝒞 ⟶ V) → ℝ

namespace Observational

variable [Observational 𝒞]

/-- **Distance** (Def 3.5) between two states of `P`, as seen by the distinguisher `D`. -/
def dist {P : 𝒞} (D : P ⟶ V) (f g : 𝟙_ 𝒞 ⟶ P) : ℝ := |obs (f ≫ D) - obs (g ≫ D)|

/-- States are **separated** by distinguishers: what no distinguisher tells apart is equal. -/
class Separated (𝒞 : Type u) [Category.{v} 𝒞] [MonoidalCategory 𝒞] [Observational 𝒞] : Prop where
  ext : ∀ {P : 𝒞} {f g : 𝟙_ 𝒞 ⟶ P}, (∀ D : P ⟶ V, obs (f ≫ D) = obs (g ≫ D)) → f = g

end Observational

namespace CoPara

open Observational

variable [Observational 𝒞] {S} [Admissible S] {H : 𝒞}

/-- An **ε-2-cell** `F ⟶_ε G` (Def 4.4) between states `F G : 𝟙 ⟶ H` of coPara: an admissible
morphism of coparameters `r` such that `F ; (H ◁ r)` and `G` are `ε(D)`-close for every
distinguisher `D`. -/
def ApproxCell (F G : of (S := S) (𝟙_ 𝒞) ⟶ of H) (r : F.M ⟶ G.M) (ε : (H ⊗ G.M ⟶ V) → ℝ) : Prop :=
  S r ∧ ∀ D, dist D (F.f ≫ H ◁ r) G.f ≤ ε D

/-- Every 2-cell is an ε-2-cell, with no error. -/
theorem Cell.approx {F G : of (S := S) (𝟙_ 𝒞) ⟶ of H} (c : F ⟶ G) : ApproxCell F G c.r (fun _ => 0) :=
  ⟨c.mem, fun D => by simp [dist, c.comm]⟩

/-- **An ε-2-cell with no error is a 2-cell**, when distinguishers separate states. -/
def ApproxCell.cell [Separated 𝒞] {F G : of (S := S) (𝟙_ 𝒞) ⟶ of H} {r : F.M ⟶ G.M}
    (h : ApproxCell F G r (fun _ => 0)) : F ⟶ G :=
  ⟨r, h.1, Separated.ext fun D => by
    have := le_antisymm (h.2 D) (abs_nonneg _)
    rwa [dist, abs_eq_zero, sub_eq_zero] at this⟩

end CoPara

end AC
