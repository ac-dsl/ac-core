/-
# §4 coPara is a bicategory

The theory of `AC/CoPara/Defs.lean`: coPara is a Mathlib `Bicategory` (Hermida–Tennent §2.2,
dualised); composing with an embedded morphism is acting on the output; blocking is invariant under
2-cells; 2-cells and ε-2-cells with no error coincide.
-/
import AC.CoPara.Defs

universe v u

set_option linter.unusedSectionVars false

namespace AC

open CategoryTheory MonoidalCategory

variable {𝒞 : Type u} [Category.{v} 𝒞] [MonoidalCategory 𝒞] {S : MorphismProperty 𝒞}

namespace CoPara

variable {X Y Z W : CoPara S} [Admissible S]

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
/-- **Acting by the embedding is acting on the output**, up to the unitor of the coparameter. -/
def compOfHomIso {A B : 𝒞} (F : X ⟶ of A) (π : A ⟶ B) :
    F ≫ ofHom π ≅ F.postcomp π :=
  isoOfComm (λ_ F.M) (Admissible.leftUnitor_hom_mem _) (Admissible.leftUnitor_inv_mem _)
    (by simp only [comp_f, comp_M, ofHom, Hom.postcomp]; monoidal)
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

namespace CoPara

open Observational

variable [Observational 𝒞] [Admissible S] {H : 𝒞}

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
