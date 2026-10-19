/-
# §4 coPara: where the adversary lives

`coPara(𝒞)` for a symmetric monoidal category `𝒞` enriched in setoids, with `𝒞` acting on itself by
its tensor (the actegory of Def 4.1):

| | |
|---|---|
| 0-cells | objects of `𝒞` |
| 1-cells `X ⟶ Y` | pairs `(M, f : X ⟶ Y ⊗ M)`; `M` is the **coparameter** |
| composition | `(M, f) ; (N, g) = (N ⊗ M, f ; (g ▷ M) ; α)` |
| identity | `(𝟙, ρ⁻¹)` |
| 2-cells `(M, f) ⇒ (M', f')` | `r : M ⟶ M'` with `f ; (Y ◁ r) ≈ f'` |

For AC (`AC/Security.lean`), `𝒞 = Sys C`: a 1-cell `∅ ⟶ H` is a resource with honest interface `H`
and adversarial interface `M`, and a 2-cell is a **simulator** — a converter on the adversarial
interfaces alone. Unlike Para's parameter, the coparameter is visible: a distinguisher sees it.

This file gives the cells and the operations on them — composition of 1-cells, the embedding of
`𝒞`, reparametrisation, identity and vertical composition of 2-cells, and whiskering of 2-cells by
1-cells. Restricting the 2-cells to a monoidal subcategory of admissible simulators is the
actegory's freedom noted in Def 4.1; it is not needed here.
-/
import AC.SetoidSMC

universe w w'

namespace AC

/-! ## Reasoning up to `≈` in a setoid-enriched category -/

namespace SetoidCat

variable {Obj : Type w} (𝒞 : SetoidCat.{w, w'} Obj) {W X Y Z : Obj}

theorem Eqv.refl (f : 𝒞.Hom X Y) : 𝒞.Eqv f f := (𝒞.setoid X Y).iseqv.refl f

variable {𝒞}

theorem Eqv.symm {f g : 𝒞.Hom X Y} (h : 𝒞.Eqv f g) : 𝒞.Eqv g f := (𝒞.setoid X Y).iseqv.symm h

theorem Eqv.trans {f g h : 𝒞.Hom X Y} (h₁ : 𝒞.Eqv f g) (h₂ : 𝒞.Eqv g h) : 𝒞.Eqv f h :=
  (𝒞.setoid X Y).iseqv.trans h₁ h₂

instance : Trans (𝒞.Eqv (X := X) (Y := Y)) (𝒞.Eqv (X := X) (Y := Y)) (𝒞.Eqv (X := X) (Y := Y)) :=
  ⟨Eqv.trans⟩

theorem Eqv.comp_left {f f' : 𝒞.Hom X Y} (h : 𝒞.Eqv f f') (g : 𝒞.Hom Y Z) :
    𝒞.Eqv (𝒞.comp f g) (𝒞.comp f' g) := 𝒞.comp_congr h (Eqv.refl 𝒞 g)

theorem Eqv.comp_right (f : 𝒞.Hom X Y) {g g' : 𝒞.Hom Y Z} (h : 𝒞.Eqv g g') :
    𝒞.Eqv (𝒞.comp f g) (𝒞.comp f g') := 𝒞.comp_congr (Eqv.refl 𝒞 f) h

/-- Reassociate `(f ; g) ; h` and use `g ; h ≈ k`. -/
theorem Eqv.assoc_right {f : 𝒞.Hom W X} {g : 𝒞.Hom X Y} {h : 𝒞.Hom Y Z} {k : 𝒞.Hom X Z}
    (e : 𝒞.Eqv (𝒞.comp g h) k) : 𝒞.Eqv (𝒞.comp (𝒞.comp f g) h) (𝒞.comp f k) :=
  Eqv.trans (𝒞.assoc f g h) (Eqv.comp_right f e)

/-- Reassociate `f ; (g ; h)` and use `f ; g ≈ k`. -/
theorem Eqv.assoc_left {f : 𝒞.Hom W X} {g : 𝒞.Hom X Y} {h : 𝒞.Hom Y Z} {k : 𝒞.Hom W Y}
    (e : 𝒞.Eqv (𝒞.comp f g) k) : 𝒞.Eqv (𝒞.comp f (𝒞.comp g h)) (𝒞.comp k h) :=
  Eqv.trans (Eqv.symm (𝒞.assoc f g h)) (Eqv.comp_left e h)

end SetoidCat

/-! ## coPara -/

namespace CoPara

variable {Obj : Type w} (𝒞 : SetoidSMC.{w, w'} Obj)

/-- A **1-cell** of `coPara(𝒞)` (Def 4.2): a morphism with an extra output, the coparameter. -/
structure Hom (X Y : Obj) where
  /-- The coparameter. -/
  M : Obj
  /-- The morphism, with the coparameter as an extra output on the right. -/
  f : 𝒞.Hom X (𝒞.tensorObj Y M)

variable {𝒞} {X Y Z : Obj}

/-- The identity 1-cell: no coparameter. -/
def id (X : Obj) : Hom 𝒞 X X := ⟨𝒞.tensorUnit, (𝒞.rightUnitor X).inv⟩

/-- Composition of 1-cells: the coparameters accumulate. -/
def comp (F : Hom 𝒞 X Y) (G : Hom 𝒞 Y Z) : Hom 𝒞 X Z :=
  ⟨𝒞.tensorObj G.M F.M, 𝒞.comp F.f (𝒞.comp (𝒞.whiskerRight G.f F.M) (𝒞.associator Z G.M F.M).hom)⟩

/-- The embedding of `𝒞` (Def 4.3): a morphism with no coparameter. -/
def ofHom (π : 𝒞.Hom X Y) : Hom 𝒞 X Y := ⟨𝒞.tensorUnit, 𝒞.comp π (𝒞.rightUnitor Y).inv⟩

/-- Act on the output by a morphism of `𝒞`, keeping the coparameter. -/
def Hom.postcomp (F : Hom 𝒞 X Y) (π : 𝒞.Hom Y Z) : Hom 𝒞 X Z := ⟨F.M, 𝒞.comp F.f (𝒞.whiskerRight π F.M)⟩

/-- Reparametrise: act on the coparameter by a morphism of `𝒞`. -/
def Hom.reparam (F : Hom 𝒞 X Y) {M' : Obj} (r : 𝒞.Hom F.M M') : Hom 𝒞 X Y :=
  ⟨M', 𝒞.comp F.f (𝒞.whiskerLeft Y r)⟩

/-- A **2-cell** `F ⇒ G` (Def 4.2): a morphism of coparameters turning `F` into `G`. -/
structure Cell (F G : Hom 𝒞 X Y) where
  r : 𝒞.Hom F.M G.M
  comm : 𝒞.Eqv (𝒞.comp F.f (𝒞.whiskerLeft Y r)) G.f

/-- Two 2-cells are equal when their morphisms of coparameters are. -/
def Cell.Eqv {F G : Hom 𝒞 X Y} (c d : Cell F G) : Prop := 𝒞.Eqv c.r d.r

/-- The identity 2-cell. -/
def Cell.id (F : Hom 𝒞 X Y) : Cell F F where
  r := 𝒞.id F.M
  comm := SetoidCat.Eqv.trans (SetoidCat.Eqv.comp_right F.f (𝒞.whiskerLeft_id Y F.M)) (𝒞.comp_id F.f)

/-- Vertical composition of 2-cells. -/
def Cell.vcomp {F G H : Hom 𝒞 X Y} (c : Cell F G) (d : Cell G H) : Cell F H where
  r := 𝒞.comp c.r d.r
  comm :=
    (SetoidCat.Eqv.comp_right _ (𝒞.whiskerLeft_comp Y c.r d.r)).trans <|
      (SetoidCat.Eqv.assoc_left c.comm).trans d.comm

/-- The tautological 2-cell into a reparametrisation. -/
def Cell.toReparam (F : Hom 𝒞 X Y) {M' : Obj} (r : 𝒞.Hom F.M M') : Cell F (F.reparam r) where
  r := r
  comm := SetoidCat.Eqv.refl _ _

open SetoidCat in
/-- Whiskering a 2-cell by a 1-cell on the right: `c ▷ G : F ; G ⇒ F' ; G`. -/
def Cell.whiskerRight {F F' : Hom 𝒞 X Y} (c : Cell F F') (G : Hom 𝒞 Y Z) :
    Cell (comp F G) (comp F' G) where
  r := 𝒞.whiskerLeft G.M c.r
  comm := by
    let a := (𝒞.associator Z G.M F.M).hom
    let a' := (𝒞.associator Z G.M F'.M).hom
    calc 𝒞.Eqv (𝒞.comp (𝒞.comp F.f (𝒞.comp (𝒞.whiskerRight G.f F.M) a))
            (𝒞.whiskerLeft Z (𝒞.whiskerLeft G.M c.r)))
          (𝒞.comp F.f (𝒞.comp (𝒞.whiskerRight G.f F.M)
            (𝒞.comp a (𝒞.whiskerLeft Z (𝒞.whiskerLeft G.M c.r))))) :=
          Eqv.trans (𝒞.assoc _ _ _) (Eqv.comp_right _ (𝒞.assoc _ _ _))
      𝒞.Eqv _ (𝒞.comp F.f (𝒞.comp (𝒞.whiskerRight G.f F.M)
            (𝒞.comp (𝒞.whiskerLeft (𝒞.tensorObj Z G.M) c.r) a'))) :=
          Eqv.comp_right _ (Eqv.comp_right _
            (Eqv.symm (𝒞.associator_naturality_right Z G.M c.r)))
      𝒞.Eqv _ (𝒞.comp F.f (𝒞.comp (𝒞.comp (𝒞.whiskerLeft Y c.r) (𝒞.whiskerRight G.f F'.M)) a')) :=
          Eqv.comp_right _ (Eqv.assoc_left (Eqv.symm (𝒞.whisker_exchange G.f c.r)))
      𝒞.Eqv _ (𝒞.comp (𝒞.comp F.f (𝒞.whiskerLeft Y c.r)) (𝒞.comp (𝒞.whiskerRight G.f F'.M) a')) :=
          Eqv.trans (Eqv.comp_right _ (𝒞.assoc _ _ _)) (Eqv.symm (𝒞.assoc _ _ _))
      𝒞.Eqv _ _ := Eqv.comp_left c.comm _

open SetoidCat in
/-- Whiskering a 2-cell by a 1-cell on the left: `F ◁ c : F ; G ⇒ F ; G'`. -/
def Cell.whiskerLeft (F : Hom 𝒞 X Y) {G G' : Hom 𝒞 Y Z} (c : Cell G G') :
    Cell (comp F G) (comp F G') where
  r := 𝒞.whiskerRight c.r F.M
  comm := by
    let a := (𝒞.associator Z G.M F.M).hom
    let a' := (𝒞.associator Z G'.M F.M).hom
    calc 𝒞.Eqv (𝒞.comp (𝒞.comp F.f (𝒞.comp (𝒞.whiskerRight G.f F.M) a))
            (𝒞.whiskerLeft Z (𝒞.whiskerRight c.r F.M)))
          (𝒞.comp F.f (𝒞.comp (𝒞.whiskerRight G.f F.M)
            (𝒞.comp a (𝒞.whiskerLeft Z (𝒞.whiskerRight c.r F.M))))) :=
          Eqv.trans (𝒞.assoc _ _ _) (Eqv.comp_right _ (𝒞.assoc _ _ _))
      𝒞.Eqv _ (𝒞.comp F.f (𝒞.comp (𝒞.whiskerRight G.f F.M)
            (𝒞.comp (𝒞.whiskerRight (𝒞.whiskerLeft Z c.r) F.M) a'))) :=
          Eqv.comp_right _ (Eqv.comp_right _
            (Eqv.symm (𝒞.associator_naturality_middle Z c.r F.M)))
      𝒞.Eqv _ (𝒞.comp F.f (𝒞.comp (𝒞.whiskerRight (𝒞.comp G.f (𝒞.whiskerLeft Z c.r)) F.M) a')) :=
          Eqv.comp_right _ (Eqv.assoc_left (Eqv.symm (𝒞.comp_whiskerRight _ _ _)))
      𝒞.Eqv _ _ := Eqv.comp_right _ (Eqv.comp_left (𝒞.whiskerRight_congr _ c.comm) _)

end CoPara

end AC
