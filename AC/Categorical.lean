/-
# §5′ The categorical reading of security

`SysQ C` is `Sys C` up to `≈`: a symmetric monoidal category in Mathlib's sense. It is
observational, and its states are separated by distinguishers. Over it, `coPara_S(SysQ C)` is a
bicategory, and

* **security is an ε-2-cell** from the ideal world to the real world (`secure_iff_approxCell`);
* **perfect security is a 2-cell** `F̄ ⟶ R̄ ≫ π̂` of `coPara_S(SysQ C)`, and conversely
  (`perfectlySecure_iff_cell`) — the real world is the coPara composite of the resource and the
  protocol, which is the postcomposite up to an invertible 2-cell (`CoPara.compOfHomIso`);
* **availability is an ε-2-cell between blocked worlds** (`available_iff_approxCell`);
* admissible simulators are closed under what `seq` and `par` do to them.

The raw definitions of `AC/Security.lean` are what proofs use; this file says what they mean.
-/
import AC.Security
import AC.Quotient
import AC.CoPara

universe v u

set_option linter.unusedSectionVars false

namespace AC

open CategoryTheory MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [Model C]
variable {P Q : Interface C}

variable (C) in
/-- **`Sys C` up to `≈`**, as a symmetric monoidal category in Mathlib's sense. -/
abbrev SysQ := (Sys C).Q

/-- An interface as an object of `SysQ C`. -/
abbrev Interface.q (P : Interface C) : SysQ C := SetoidSMC.Q.of P

/-- A converter as a morphism of `SysQ C`. -/
abbrev Converter.q (α : Converter P Q) : P.q ⟶ Q.q := SetoidSMC.Q.hom (𝒞 := Sys C) α

theorem Converter.q_eq_q {α β : Converter P Q} : α.q = β.q ↔ α ≈ β := SetoidSMC.Q.hom_eq_hom

theorem Converter.q_surjective (f : P.q ⟶ Q.q) : ∃ α : Converter P Q, α.q = f :=
  SetoidSMC.Q.hom_surjective f

@[simp] theorem Converter.q_comp {S : Interface C} (α : Converter P Q) (β : Converter Q S) :
    (α.comp β).q = α.q ≫ β.q := rfl

@[simp] theorem Converter.q_parR {S : Interface C} (β : Converter Q S) :
    (Converter.parR P β).q = P.q ◁ β.q := rfl

@[simp] theorem Converter.q_parL {S : Interface C} (α : Converter P Q) :
    (α.parL S).q = α.q ▷ S.q := rfl

/-- `SysQ C` is observational: its verdict object is `𝕍`, and `obs` descends to classes. -/
noncomputable instance : Observational (SysQ C) where
  V := (Interface.verdict (C := C)).q
  obs := Quotient.lift (fun W => obs W) (fun _ _ h => obs_congr h)

theorem Observational.dist_q (D : Converter P Interface.verdict) (W W' : Converter Interface.empty P) :
    Observational.dist (𝒞 := SysQ C) D.q W.q W'.q = AC.dist D W W' := rfl

/-- **In `SysQ C`, distinguishers separate states** — the quotient form of `resource_equiv_iff`. -/
instance : Observational.Separated (SysQ C) where
  ext {P} f g h := by
    obtain ⟨W, rfl⟩ := Converter.q_surjective (P := Interface.empty) (Q := P.as) f
    obtain ⟨W', rfl⟩ := Converter.q_surjective (P := Interface.empty) (Q := P.as) g
    exact Converter.q_eq_q.2 (resource_equiv_iff.2 fun D => h D.q)

/-! ## Resources as 1-cells of coPara -/

variable {S : MorphismProperty (SysQ C)} [Admissible S]

/-- The state `𝟙 = ∅` of coPara over `SysQ C`. -/
abbrev CoPara.unit : CoPara S := CoPara.of (𝟙_ (SysQ C))

/-- A resource with honest interface `H` and adversarial interface `E`, as a 1-cell `∅ ⟶ H` of
`coPara_S(SysQ C)` with coparameter `E`. -/
def Resource.bar {H E : Interface C} (R : Converter Interface.empty (H ⊕ᵢ E)) :
    (CoPara.unit : CoPara S) ⟶ CoPara.of H.q := ⟨E.q, R.q⟩

variable {HR ER HF EF Z : Interface C}

/-- **Security is an ε-2-cell** (Def 5.1, categorically): `σ` is an ε-2-cell of `coPara_S(SysQ C)`
from the ideal world `F̄` to the real world `R̄` acted on by `π`. -/
theorem secure_iff_approxCell {R : Converter Interface.empty (HR ⊕ᵢ ER)} {π : Converter HR HF}
    {F : Converter Interface.empty (HF ⊕ᵢ EF)} {σ : Converter EF ER} (hσ : S σ.q)
    {ε : ((HF ⊕ᵢ ER).q ⟶ Observational.V) → ℝ} :
    Secure R π F σ (fun D => ε D.q) ↔
      CoPara.ApproxCell (Resource.bar (S := S) F) ((Resource.bar R).postcomp π.q) σ.q ε := by
  refine ⟨fun h => ⟨hσ, fun D => ?_⟩, fun h D => h.2 D.q⟩
  obtain ⟨D, rfl⟩ := Converter.q_surjective D
  exact h D

/-- **Perfect security is a 2-cell**: a perfectly secure admissible simulator is a 2-cell
`F̄ ⟶ R̄ ≫ π̂` of `coPara_S(SysQ C)`, where `R̄ ≫ π̂` is the composite of 1-cells. -/
noncomputable def Secure.cell {R : Converter Interface.empty (HR ⊕ᵢ ER)} {π : Converter HR HF}
    {F : Converter Interface.empty (HF ⊕ᵢ EF)} {σ : Converter EF ER} (hσ : S σ.q)
    (h : Secure R π F σ (fun _ => 0)) :
    Resource.bar (S := S) F ⟶ Resource.bar R ≫ CoPara.ofHom π.q :=
  CoPara.ApproxCell.cell ((secure_iff_approxCell hσ (ε := fun _ => 0)).1 h) ≫
    (CoPara.compOfHomIso _ _).inv

/-- **Perfect security is exactly a 2-cell**: there is a perfectly secure admissible simulator iff
there is a 2-cell from the ideal world to the real world in `coPara_S(SysQ C)`. -/
theorem perfectlySecure_iff_cell {R : Converter Interface.empty (HR ⊕ᵢ ER)} {π : Converter HR HF}
    {F : Converter Interface.empty (HF ⊕ᵢ EF)} :
    (∃ σ : Converter EF ER, S σ.q ∧ Secure R π F σ (fun _ => 0)) ↔
      Nonempty (Resource.bar (S := S) F ⟶ Resource.bar R ≫ CoPara.ofHom π.q) := by
  refine ⟨fun ⟨σ, hσ, h⟩ => ⟨Secure.cell hσ h⟩, fun ⟨c⟩ => ?_⟩
  let c' := c ≫ (CoPara.compOfHomIso _ _).hom
  obtain ⟨σ, hσ⟩ := Converter.q_surjective (P := EF) (Q := ER) c'.r
  refine ⟨σ, hσ ▸ c'.mem, (secure_iff_approxCell (hσ ▸ c'.mem) (ε := fun _ => 0)).2 ?_⟩
  have := CoPara.Cell.approx c'
  rwa [← hσ] at this

/-- **Availability is an ε-2-cell between the blocked worlds** (Def 5.2, categorically): the
identity of `Z` is an ε-2-cell from the blocked ideal world to the blocked real world. -/
theorem available_iff_approxCell {R : Converter Interface.empty (HR ⊕ᵢ ER)} {π : Converter HR HF}
    {F : Converter Interface.empty (HF ⊕ᵢ EF)} {βR : Converter ER Z} {βF : Converter EF Z}
    {ε : ((HF ⊕ᵢ Z).q ⟶ Observational.V) → ℝ} :
    Available R π F βR βF (fun D => ε D.q) ↔
      CoPara.ApproxCell ((Resource.bar (S := S) F).reparam βF.q)
        (((Resource.bar R).postcomp π.q).reparam βR.q) (𝟙 _) ε := by
  refine ⟨fun h => ⟨S.id_mem _, fun D => ?_⟩, fun h D => ?_⟩
  · obtain ⟨D, rfl⟩ := Converter.q_surjective D
    simp only [CoPara.Hom.reparam, MonoidalCategory.whiskerLeft_id, Category.comp_id]
    exact (dist_comm (C := C) D _ _).trans_le (h D)
  · have := h.2 D.q
    simp only [CoPara.Hom.reparam, MonoidalCategory.whiskerLeft_id, Category.comp_id] at this
    exact (dist_comm (C := C) D _ _).trans_le this

/-! ## Admissible simulators are closed under composition of constructions -/

/-- `seq` composes simulators: if `τ` and `σ` are admissible, so is `τ ; σ`. -/
theorem Admissible.q_comp {A B D : Interface C} {τ : Converter A B} {σ : Converter B D}
    (hτ : S τ.q) (hσ : S σ.q) : S (τ.comp σ).q := S.comp_mem _ _ hτ hσ

/-- `par` pairs simulators: if `σ` and `σ'` are admissible, so is `σ ‖ σ'`. -/
theorem Admissible.q_par {A B A' B' : Interface C} {σ : Converter A B} {σ' : Converter A' B'}
    (hσ : S σ.q) (hσ' : S σ'.q) : S (σ.par σ').q :=
  S.comp_mem _ _ (Admissible.whiskerRight_mem _ _ hσ) (Admissible.whiskerLeft_mem _ _ hσ')

end AC
