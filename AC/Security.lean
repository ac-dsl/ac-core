/-
# §5 Security and availability

Everything here lives in `coPara(Sys C)`, in the hom-category of 1-cells `∅ ⟶ H` — resources with
honest interface `H` and adversarial interface their coparameter.

**The data of a construction statement.**

| name | kind | role |
|---|---|---|
| `HR`, `ER` | interfaces | honest and adversarial interfaces of the **assumed** resource |
| `HF`, `EF` | interfaces | honest and adversarial interfaces of the **constructed** resource |
| `R : ∅ ⟶ HR ⊕ ER` | morphism of `Sys C` | the assumed resource; the 1-cell `R̄ = (ER, R) : ∅ ⟶ HR` |
| `F : ∅ ⟶ HF ⊕ EF` | morphism of `Sys C` | the constructed resource; the 1-cell `F̄ = (EF, F) : ∅ ⟶ HF` |
| `π : HR ⟶ HF` | morphism of `Sys C` | the protocol, on honest ports only |
| `Z` | interface | "nobody attacks" |
| `βR : ER ⟶ Z`, `βF : EF ⟶ Z` | morphisms of `Sys C` | blocking converters, part of the specification |
| `σ : EF ⟶ ER` | morphism of `Sys C` | the simulator |

* The **real world** is `R̄` acted on by `π`: the 1-cell `(ER, R ; (π ▷ ER)) : ∅ ⟶ HF`.
* **Security** (Def 5.1): `σ` is an **ε-2-cell** `F̄ ⇒ real` — for every distinguisher
  `D : HF ⊕ ER ⟶ 𝕍`, `d_D(F ; (HF ◁ σ), R ; (π ▷ ER)) ≤ ε(D)`. At `ε = 0` it is a 2-cell of coPara.
* **Availability** (Def 5.2): the blocking converters are 2-cells into reparametrisations at `Z`,
  `real ⇒ (Z, R ; (π ▷ ER) ; (HF ◁ βR))` and `F̄ ⇒ (Z, F ; (HF ◁ βF))`, and their targets are
  ε-close: a cospan of 2-cells, commuting up to `ε`.
* A **construction** (Def 5.3) is both.

Errors are functions of the distinguisher (D-20), not numbers: a computational step's error is the
advantage of an explicit reduction built from `D`.

Composition (`seq`) is whiskering then vertical composition of ε-2-cells; each step's error is
evaluated at the distinguisher with the other step's converter absorbed.
-/
import AC.Pair
import AC.CoPara

universe v u

namespace AC

open CategoryTheory MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [Model C]
variable {P Q : Interface C}

/-! ## For resources, contextual equivalence is indistinguishability -/

/-- A context's resource, moved past a resource `W`: `W₀ ; (W ▷ X) ≈ W ; ρ⁻¹ ; (Q ◁ W₀')`. -/
theorem ctx_absorb (W : Converter Interface.empty Q)
    {X : Interface C} (W₀ : Converter Interface.empty (Interface.empty ⊕ᵢ X)) :
    W₀.comp (W.parL X) ≈ W.comp ((Converter.relay (Relabel.rightUnitorInv Q)).comp
      (Converter.parR Q (W₀.comp (Converter.relay (Relabel.leftUnitor X))))) := by
  set W₁ := W₀.comp (Converter.relay (Relabel.leftUnitor X))
  have h₀ : W₀ ≈ (Converter.relay (Relabel.leftUnitorInv Interface.empty)).comp
      (Converter.parR Interface.empty W₁) :=
    calc W₀ ≈ W₀.comp ((Converter.relay (Relabel.leftUnitor X)).comp
            (Converter.relay (Relabel.leftUnitorInv X))) :=
          (Converter.compIdIso W₀).equiv.symm.trans (Converter.Equiv.comp_right _
            (relay_inverse (by rintro (e | x); exacts [PEmpty.elim e, rfl])).symm)
      _ ≈ W₁.comp (Converter.relay (Relabel.leftUnitorInv X)) := (Converter.Equiv.assoc _ _ _).symm
      _ ≈ _ := natural_of (natLeftUnitorInv W₁)
  have hl : Converter.relay (Relabel.leftUnitorInv (Interface.empty (C := C))) ≈
      Converter.relay (Relabel.rightUnitorInv Interface.empty) :=
    relay_congr (by rintro (e | e) <;> exact PEmpty.elim e)
  calc W₀.comp (W.parL X)
      ≈ ((Converter.relay (Relabel.leftUnitorInv Interface.empty)).comp
          (Converter.parR Interface.empty W₁)).comp (W.parL X) := h₀.comp_left _
    _ ≈ (Converter.relay (Relabel.leftUnitorInv Interface.empty)).comp
          ((W.parL Interface.empty).comp (Converter.parR Q W₁)) :=
        (Converter.Equiv.assoc _ _ _).trans
          (Converter.Equiv.comp_right _ (commuteIso W W₁).symm.equiv)
    _ ≈ ((Converter.relay (Relabel.rightUnitorInv Interface.empty)).comp
          (W.parL Interface.empty)).comp (Converter.parR Q W₁) :=
        (Converter.Equiv.assoc _ _ _).symm.trans ((hl.comp_left _).comp_left _)
    _ ≈ (W.comp (Converter.relay (Relabel.rightUnitorInv Q))).comp (Converter.parR Q W₁) :=
        (natural_of (natRightUnitorInv W)).symm.comp_left _
    _ ≈ _ := Converter.Equiv.assoc _ _ _

/-- **For resources, contextual equivalence is indistinguishability**: two resources are equal in
`Sys C` exactly when every distinguisher sees them alike. -/
theorem resource_equiv_iff {W W' : Converter Interface.empty Q} :
    W ≈ W' ↔ ∀ D : Converter Q Interface.verdict, obs (W.comp D) = obs (W'.comp D) := by
  refine ⟨fun h D => obs_congr (h.comp_left D), fun h X W₀ D => ?_⟩
  rw [obs_congr ((ctx_absorb W W₀).comp_left D), obs_congr ((ctx_absorb W' W₀).comp_left D),
    obs_congr (Converter.Equiv.assoc _ _ _), obs_congr (Converter.Equiv.assoc _ _ _)]
  exact h _

theorem equiv_of_dist {W W' : Converter Interface.empty Q}
    (h : ∀ D : Converter Q Interface.verdict, dist D W W' ≤ 0) : W ≈ W' :=
  resource_equiv_iff.2 fun D => by
    have := le_antisymm (h D) (dist_nonneg D W W')
    simpa [dist, sub_eq_zero] using this

/-! ## Security, availability, constructions -/

variable {HR ER HF EF Z : Interface C}

/-- A resource with honest interface `H` and adversarial interface `E`, as a 1-cell of
`coPara(Sys C)`. -/
@[reducible] def Resource.bar {H E : Interface C} (R : Converter Interface.empty (H ⊕ᵢ E)) :
    CoPara.Hom (Sys C) Interface.empty H := ⟨E, R⟩

/-- An **ε-2-cell** `r : F ⇒_ε G` (Def 4.4) between 1-cells `∅ ⟶ H` of `coPara(Sys C)`. -/
def ApproxCell {H : Interface C} (F G : CoPara.Hom (Sys C) Interface.empty H)
    (r : Converter F.M G.M) (ε : Converter (H ⊕ᵢ G.M) Interface.verdict → ℝ) : Prop :=
  ∀ D, dist D (F.reparam (𝒞 := Sys C) r).f G.f ≤ ε D

/-- **An ε-2-cell with no error is a 2-cell** of `coPara(Sys C)`. -/
def ApproxCell.cell {H : Interface C} {F G : CoPara.Hom (Sys C) Interface.empty H}
    {r : Converter F.M G.M} (h : ApproxCell F G r (fun _ => 0)) : CoPara.Cell F G where
  r := r
  comm := equiv_of_dist h

/-- **Security** (Def 5.1): the simulator `σ` is an ε-2-cell from the ideal world `F̄` to the real
world, `R̄` acted on by the protocol `π`. -/
def Secure (R : Converter Interface.empty (HR ⊕ᵢ ER)) (π : Converter HR HF)
    (F : Converter Interface.empty (HF ⊕ᵢ EF)) (σ : Converter EF ER)
    (ε : Converter (HF ⊕ᵢ ER) Interface.verdict → ℝ) : Prop :=
  ApproxCell (Resource.bar F) ((Resource.bar R).postcomp (𝒞 := Sys C) π) σ ε

/-- **Perfect security is a 2-cell**: with no error, the simulator is a 2-cell of `coPara(Sys C)` from
the ideal world to the real one. -/
def Secure.cell {R : Converter Interface.empty (HR ⊕ᵢ ER)} {π : Converter HR HF}
    {F : Converter Interface.empty (HF ⊕ᵢ EF)} {σ : Converter EF ER}
    (h : Secure R π F σ (fun _ => 0)) :
    CoPara.Cell (Resource.bar F) ((Resource.bar R).postcomp (𝒞 := Sys C) π) :=
  ApproxCell.cell h

/-- **Availability** (Def 5.2): with nobody attacking — the adversarial ports of both worlds blocked
into `Z` — the real and the ideal world are ε-close. -/
def Available (R : Converter Interface.empty (HR ⊕ᵢ ER)) (π : Converter HR HF)
    (F : Converter Interface.empty (HF ⊕ᵢ EF)) (βR : Converter ER Z) (βF : Converter EF Z)
    (ε : Converter (HF ⊕ᵢ Z) Interface.verdict → ℝ) : Prop :=
  ∀ D, dist D (((Resource.bar R).postcomp (𝒞 := Sys C) π).reparam (𝒞 := Sys C) βR).f
    ((Resource.bar F).reparam (𝒞 := Sys C) βF).f ≤ ε D

/-- **Construction** (Def 5.3): `π` constructs `F` from `R`, with simulator `σ` and blocking
converters `βR`, `βF`, within errors `εa` (availability) and `εs` (security). -/
structure Constructs (R : Converter Interface.empty (HR ⊕ᵢ ER)) (π : Converter HR HF)
    (F : Converter Interface.empty (HF ⊕ᵢ EF)) (βR : Converter ER Z) (βF : Converter EF Z)
    (σ : Converter EF ER) (εa : Converter (HF ⊕ᵢ Z) Interface.verdict → ℝ)
    (εs : Converter (HF ⊕ᵢ ER) Interface.verdict → ℝ) : Prop where
  availability : Available R π F βR βF εa
  security : Secure R π F σ εs

/-- Unfolded security: what a proof of security has to show. -/
theorem secure_iff {R : Converter Interface.empty (HR ⊕ᵢ ER)} {π : Converter HR HF}
    {F : Converter Interface.empty (HF ⊕ᵢ EF)} {σ : Converter EF ER}
    {ε : Converter (HF ⊕ᵢ ER) Interface.verdict → ℝ} :
    Secure R π F σ ε ↔ ∀ D, dist D (F.comp (Converter.parR HF σ)) (R.comp (π.parL ER)) ≤ ε D :=
  Iff.rfl

/-- Unfolded availability. -/
theorem available_iff {R : Converter Interface.empty (HR ⊕ᵢ ER)} {π : Converter HR HF}
    {F : Converter Interface.empty (HF ⊕ᵢ EF)} {βR : Converter ER Z} {βF : Converter EF Z}
    {ε : Converter (HF ⊕ᵢ Z) Interface.verdict → ℝ} :
    Available R π F βR βF ε ↔ ∀ D, dist D ((R.comp (π.parL ER)).comp (Converter.parR HF βR))
      (F.comp (Converter.parR HF βF)) ≤ ε D :=
  Iff.rfl

/-! ## Composing constructions -/

/-- Doing nothing constructs a resource from itself, at no cost. -/
theorem Constructs.refl (R : Converter Interface.empty (HR ⊕ᵢ ER)) (β : Converter ER Z) :
    Constructs R (Converter.id HR) R β β (Converter.id ER) (fun _ => 0) (fun _ => 0) where
  availability := available_iff.2 fun D => by
    have e : (R.comp ((Converter.id HR).parL ER)).comp (Converter.parR HR β) ≈
        R.comp (Converter.parR HR β) :=
      ((Converter.Equiv.comp_right R (parLIdIso HR ER).equiv).trans
        (Converter.compIdIso R).equiv).comp_left _
    rw [dist_congr e (Converter.Equiv.refl _), dist_self]
  security := secure_iff.2 fun D => by
    rw [dist_congr (Converter.Equiv.comp_right R (parRIdIso HR ER).equiv)
      (Converter.Equiv.comp_right R (parLIdIso HR ER).equiv), dist_self]

variable {HT ET HU EU : Interface C}

/-- **`seq`: constructions compose, and the errors add — each at an absorbed distinguisher.**

From `R --π--> T` with simulator `σ` and `T --ρ--> U` with simulator `τ`, the stacked protocol
`π ; ρ` constructs `U` from `R`, with the composite simulator `τ ; σ` derived, not written: the
*second* step's simulator runs first. In coPara this is whiskering the first ε-2-cell by `ρ` and
composing it vertically with the second. -/
theorem Constructs.seq {R : Converter Interface.empty (HR ⊕ᵢ ER)}
    {T : Converter Interface.empty (HT ⊕ᵢ ET)} {U : Converter Interface.empty (HU ⊕ᵢ EU)}
    {π : Converter HR HT} {ρ : Converter HT HU}
    {βR : Converter ER Z} {βT : Converter ET Z} {βU : Converter EU Z}
    {σ : Converter ET ER} {τ : Converter EU ET}
    {ε₁a : Converter (HT ⊕ᵢ Z) Interface.verdict → ℝ} {ε₁s : Converter (HT ⊕ᵢ ER) Interface.verdict → ℝ}
    {ε₂a : Converter (HU ⊕ᵢ Z) Interface.verdict → ℝ} {ε₂s : Converter (HU ⊕ᵢ ET) Interface.verdict → ℝ}
    (h₁ : Constructs R π T βR βT σ ε₁a ε₁s) (h₂ : Constructs T ρ U βT βU τ ε₂a ε₂s) :
    Constructs R (π.comp ρ) U βR βU (τ.comp σ)
      (fun D => ε₁a ((ρ.parL Z).comp D) + ε₂a D)
      (fun D => ε₁s ((ρ.parL ER).comp D) + ε₂s ((Converter.parR HU σ).comp D)) where
  availability := available_iff.2 fun D => by
    have f₁ : (R.comp ((π.comp ρ).parL ER)).comp (Converter.parR HU βR) ≈
        ((R.comp (π.parL ER)).comp (Converter.parR HT βR)).comp (ρ.parL Z) :=
      calc _ ≈ (R.comp ((π.parL ER).comp (ρ.parL ER))).comp (Converter.parR HU βR) :=
            (Converter.Equiv.comp_right R (parLCompIso π ρ ER).equiv).comp_left _
        _ ≈ (R.comp (π.parL ER)).comp ((ρ.parL ER).comp (Converter.parR HU βR)) :=
            ((Converter.assocIso _ _ _).symm.equiv.comp_left _).trans
              (Converter.assocIso _ _ _).equiv
        _ ≈ (R.comp (π.parL ER)).comp ((Converter.parR HT βR).comp (ρ.parL Z)) :=
            Converter.Equiv.comp_right _ (commuteIso ρ βR).equiv
        _ ≈ _ := (Converter.assocIso _ _ _).symm.equiv
    have f₂ : (T.comp (Converter.parR HT βT)).comp (ρ.parL Z) ≈
        (T.comp (ρ.parL ET)).comp (Converter.parR HU βT) :=
      calc _ ≈ T.comp ((Converter.parR HT βT).comp (ρ.parL Z)) := (Converter.assocIso _ _ _).equiv
        _ ≈ T.comp ((ρ.parL ET).comp (Converter.parR HU βT)) :=
            Converter.Equiv.comp_right _ (commuteIso ρ βT).symm.equiv
        _ ≈ _ := (Converter.assocIso _ _ _).symm.equiv
    rw [dist_congr f₁ (Converter.Equiv.refl _)]
    calc _ ≤ dist D (((R.comp (π.parL ER)).comp (Converter.parR HT βR)).comp (ρ.parL Z))
            ((T.comp (Converter.parR HT βT)).comp (ρ.parL Z)) +
          dist D ((T.comp (Converter.parR HT βT)).comp (ρ.parL Z)) (U.comp (Converter.parR HU βU)) :=
          dist_triangle _ _ _ _
      _ = dist ((ρ.parL Z).comp D) ((R.comp (π.parL ER)).comp (Converter.parR HT βR))
            (T.comp (Converter.parR HT βT)) +
          dist D ((T.comp (ρ.parL ET)).comp (Converter.parR HU βT)) (U.comp (Converter.parR HU βU)) := by
          rw [dist_reindex, dist_congr f₂ (Converter.Equiv.refl _)]
      _ ≤ _ := add_le_add (available_iff.1 h₁.availability _) (available_iff.1 h₂.availability D)
  security := secure_iff.2 fun D => by
    have e₁ : U.comp (Converter.parR HU (τ.comp σ)) ≈
        (U.comp (Converter.parR HU τ)).comp (Converter.parR HU σ) :=
      (Converter.Equiv.comp_right U (parRCompIso τ σ HU).equiv).trans
        (Converter.assocIso _ _ _).symm.equiv
    have e₂ : (T.comp (ρ.parL ET)).comp (Converter.parR HU σ) ≈
        (T.comp (Converter.parR HT σ)).comp (ρ.parL ER) :=
      calc _ ≈ T.comp ((ρ.parL ET).comp (Converter.parR HU σ)) := (Converter.assocIso _ _ _).equiv
        _ ≈ T.comp ((Converter.parR HT σ).comp (ρ.parL ER)) :=
            Converter.Equiv.comp_right _ (commuteIso ρ σ).equiv
        _ ≈ _ := (Converter.assocIso _ _ _).symm.equiv
    have e₃ : R.comp ((π.comp ρ).parL ER) ≈ (R.comp (π.parL ER)).comp (ρ.parL ER) :=
      (Converter.Equiv.comp_right R (parLCompIso π ρ ER).equiv).trans
        (Converter.assocIso _ _ _).symm.equiv
    rw [dist_congr e₁ e₃]
    calc _ ≤ dist D ((U.comp (Converter.parR HU τ)).comp (Converter.parR HU σ))
            ((T.comp (ρ.parL ET)).comp (Converter.parR HU σ)) +
          dist D ((T.comp (ρ.parL ET)).comp (Converter.parR HU σ))
            ((R.comp (π.parL ER)).comp (ρ.parL ER)) := dist_triangle _ _ _ _
      _ = dist ((Converter.parR HU σ).comp D) (U.comp (Converter.parR HU τ)) (T.comp (ρ.parL ET)) +
          dist ((ρ.parL ER).comp D) (T.comp (Converter.parR HT σ)) (R.comp (π.parL ER)) := by
          rw [dist_reindex, dist_congr e₂ (Converter.Equiv.refl _), dist_reindex]
      _ ≤ _ := by rw [add_comm]; exact add_le_add (secure_iff.1 h₁.security _) (secure_iff.1 h₂.security _)

/-- Looser error bounds. -/
theorem Constructs.mono {R : Converter Interface.empty (HR ⊕ᵢ ER)} {π : Converter HR HF}
    {F : Converter Interface.empty (HF ⊕ᵢ EF)} {βR : Converter ER Z} {βF : Converter EF Z}
    {σ : Converter EF ER} {εa εa' : Converter (HF ⊕ᵢ Z) Interface.verdict → ℝ}
    {εs εs' : Converter (HF ⊕ᵢ ER) Interface.verdict → ℝ}
    (h : Constructs R π F βR βF σ εa εs) (ha : ∀ D, εa D ≤ εa' D) (hs : ∀ D, εs D ≤ εs' D) :
    Constructs R π F βR βF σ εa' εs' where
  availability D := (h.availability D).trans (ha D)
  security D := (h.security D).trans (hs D)

/-! ## Side by side -/

section par

variable {H E H' E' K K' F F' : Interface C}

/-- Converters on the honest halves of a pair act on its components. -/
theorem pair_comp_parL_par (f : Converter H K) (f' : Converter H' K')
    (W : Converter Interface.empty (H ⊕ᵢ E)) (W' : Converter Interface.empty (H' ⊕ᵢ E')) :
    (W.pair W').comp ((f.par f').parL (E ⊕ᵢ E')) ≈ (W.comp (f.parL E)).pair (W'.comp (f'.parL E')) :=
  calc (W.pair W').comp ((f.par f').parL (E ⊕ᵢ E'))
      ≈ ((W.pair W').comp ((f.parL H').parL (E ⊕ᵢ E'))).comp
          ((Converter.parR K f').parL (E ⊕ᵢ E')) :=
        (Converter.Equiv.comp_right _ (parLCompIso _ _ _).equiv).trans (Converter.Equiv.assoc _ _ _).symm
    _ ≈ ((W.comp (f.parL E)).pair W').comp ((Converter.parR K f').parL (E ⊕ᵢ E')) :=
        (pair_actHL f W W').symm.comp_left _
    _ ≈ _ := (pair_actHR f' _ W').symm

/-- Converters on the adversarial halves of a pair act on its components. -/
theorem pair_comp_parR_par (g : Converter E F) (g' : Converter E' F')
    (W : Converter Interface.empty (H ⊕ᵢ E)) (W' : Converter Interface.empty (H' ⊕ᵢ E')) :
    (W.pair W').comp (Converter.parR (H ⊕ᵢ H') (g.par g')) ≈
      (W.comp (Converter.parR H g)).pair (W'.comp (Converter.parR H' g')) :=
  calc (W.pair W').comp (Converter.parR (H ⊕ᵢ H') (g.par g'))
      ≈ ((W.pair W').comp (Converter.parR (H ⊕ᵢ H') (g.parL E'))).comp
          (Converter.parR (H ⊕ᵢ H') (Converter.parR F g')) :=
        (Converter.Equiv.comp_right _ (parRCompIso _ _ _).equiv).trans (Converter.Equiv.assoc _ _ _).symm
    _ ≈ ((W.comp (Converter.parR H g)).pair W').comp
          (Converter.parR (H ⊕ᵢ H') (Converter.parR F g')) :=
        (pair_actAL g W W').symm.comp_left _
    _ ≈ _ := (pair_actAR g' _ W').symm

variable {HX EX HY EY HX' EX' HY' EY' Z' : Interface C}

/-- **`par`: constructions side by side.** Each step's error is evaluated at the distinguisher with
the *other component's world at that point of the hybrid* absorbed: the right component is swapped
first, while the left is in its ideal world; then the left, while the right is in its real world. -/
theorem Constructs.par {X : Converter Interface.empty (HX ⊕ᵢ EX)}
    {Y : Converter Interface.empty (HY ⊕ᵢ EY)} {X' : Converter Interface.empty (HX' ⊕ᵢ EX')}
    {Y' : Converter Interface.empty (HY' ⊕ᵢ EY')} {π : Converter HX HY} {π' : Converter HX' HY'}
    {βX : Converter EX Z} {βY : Converter EY Z} {βX' : Converter EX' Z'} {βY' : Converter EY' Z'}
    {σ : Converter EY EX} {σ' : Converter EY' EX'}
    {ε₁a : Converter (HY ⊕ᵢ Z) Interface.verdict → ℝ} {ε₁s : Converter (HY ⊕ᵢ EX) Interface.verdict → ℝ}
    {ε₂a : Converter (HY' ⊕ᵢ Z') Interface.verdict → ℝ}
    {ε₂s : Converter (HY' ⊕ᵢ EX') Interface.verdict → ℝ}
    (h₁ : Constructs X π Y βX βY σ ε₁a ε₁s) (h₂ : Constructs X' π' Y' βX' βY' σ' ε₂a ε₂s) :
    Constructs (X.pair X') (π.par π') (Y.pair Y') (βX.par βX') (βY.par βY') (σ.par σ')
      (fun D => ε₁a ((((X'.comp (π'.parL EX')).comp (Converter.parR HY' βX')).absorbR HY Z).comp D) +
        ε₂a (((Y.comp (Converter.parR HY βY)).absorbL HY' Z').comp D))
      (fun D => ε₁s (((X'.comp (π'.parL EX')).absorbR HY EX).comp D) +
        ε₂s (((Y.comp (Converter.parR HY σ)).absorbL HY' EX').comp D)) where
  availability := available_iff.2 fun D => by
    have eR := ((pair_comp_parL_par π π' X X').comp_left (Converter.parR (HY ⊕ᵢ HY') (βX.par βX'))).trans
      (pair_comp_parR_par βX βX' (X.comp (π.parL EX)) (X'.comp (π'.parL EX')))
    rw [dist_congr eR (pair_comp_parR_par βY βY' Y Y')]
    calc _ ≤ _ := dist_triangle D _
          (((Y.comp (Converter.parR HY βY))).pair
            ((X'.comp (π'.parL EX')).comp (Converter.parR HY' βX'))) _
      _ = _ := by rw [dist_pair_left, dist_pair_right]
      _ ≤ _ := add_le_add (available_iff.1 h₁.availability _) (available_iff.1 h₂.availability _)
  security := secure_iff.2 fun D => by
    rw [dist_congr (pair_comp_parR_par σ σ' Y Y') (pair_comp_parL_par π π' X X')]
    calc _ ≤ _ := dist_triangle D _
          ((Y.comp (Converter.parR HY σ)).pair (X'.comp (π'.parL EX'))) _
      _ = _ := by rw [dist_pair_right, dist_pair_left]
      _ ≤ _ := by
        rw [add_comm]
        exact add_le_add (secure_iff.1 h₁.security _) (secure_iff.1 h₂.security _)

/-- **`frame`: a construction stays valid beside an untouched resource `W`.** The error is the
step's own, at the distinguisher with `W` absorbed. -/
theorem Constructs.frame {X : Converter Interface.empty (HX ⊕ᵢ EX)}
    {Y : Converter Interface.empty (HY ⊕ᵢ EY)} {π : Converter HX HY}
    {βX : Converter EX Z} {βY : Converter EY Z} {σ : Converter EY EX}
    {εa : Converter (HY ⊕ᵢ Z) Interface.verdict → ℝ} {εs : Converter (HY ⊕ᵢ EX) Interface.verdict → ℝ}
    (h : Constructs X π Y βX βY σ εa εs) (W : Converter Interface.empty (H' ⊕ᵢ E'))
    (βW : Converter E' Z') :
    Constructs (X.pair W) (π.par (Converter.id H')) (Y.pair W) (βX.par βW) (βY.par βW)
      (σ.par (Converter.id E'))
      (fun D => εa ((((W.comp ((Converter.id H').parL E')).comp
        (Converter.parR H' βW)).absorbR HY Z).comp D))
      (fun D => εs (((W.comp ((Converter.id H').parL E')).absorbR HY EX).comp D)) :=
  (h.par (Constructs.refl W βW)).mono (fun _ => by simp) (fun _ => by simp)

end par

end AC
