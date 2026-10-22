/-
# §5–6 Security and availability: theory

*The definitions used here are in `AC/Security/Defs.lean`; this file is their theory.*

Everything here lives in `coPara(Sys C)`, in the hom-category of 1-cells `∅ ⟶ H` — resources with
honest interface `H` and adversarial interface their coparameter. The definitions are stated on raw
converters; `AC/Security/Categorical.lean` proves that they are the categorical notions below. Every
equation between systems is proved in `SysQ C` (`AC/SysQ.lean`).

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
| `𝒟a`, `𝒟s` | sets of distinguishers | whom availability and security are claimed against |

* The **real world** is `R̄` acted on by `π`: the 1-cell `(ER, R ; (π ▷ ER)) : ∅ ⟶ HF`.
* **Security** (Def 5.1): `σ` is an **ε-2-cell** `F̄ ⇒ real` — for every distinguisher
  `D ∈ 𝒟s`, `d_D(F ; (HF ◁ σ), R ; (π ▷ ER)) ≤ ε(D)`. At `ε = 0` it is a 2-cell of coPara.
* **Availability** (Def 5.2): the blocked real and ideal worlds are ε-close.
* A **construction** (Def 5.3) is both.

**Classes of distinguishers** (§6). The core never says what "efficient" means. A composition
theorem holds whenever the classes are **closed under the absorptions** its proof performs: in
`seq`, absorbing the second protocol or the first simulator into the distinguisher; in `par`,
absorbing the other component's world. These closure hypotheses are exactly where a complexity
notion enters — "an efficient distinguisher composed with an efficient system is efficient" — and an
instance package discharges them for its own notion of efficiency. Against all distinguishers
(`Constructs`) they hold by `simp`, which is their default proof.

**Resources side by side.** `pair X X'` is the tensor of the two 1-cells: their tensor in `Sys C`
followed by the middle-four interchange of `⊕` (`tensorμ`). A pair is one component followed by a
converter that runs the other itself (`pair_absorbR`, `pair_absorbL`), so what a distinguisher sees
of a pair with one component changed is what the distinguisher with the other component absorbed
sees of that component alone (`dist_pair_left`, `dist_pair_right`).
-/
import AC.Security.Defs

universe v u

namespace AC

open CategoryTheory MonoidalCategory BraidedCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [Model C]

/-! ## Resources side by side -/

section pair

variable {H E H' E' K F K' F' : Interface C}
variable (W : Converter Interface.empty (H ⊕ᵢ E)) (W' : Converter Interface.empty (H' ⊕ᵢ E'))

/-- `pair` is reducible: its state is the components' states, seen by `simp` and unification
(a test). -/
example : (W.pair W').State = 𝟙_ C ⊗ (W'.State ⊗ (W.State ⊗ 𝟙_ C)) := by with_reducible rfl

theorem q_pair : (W.pair W').q = (λ_ (𝟙_ _)).inv ≫ (W.q ⊗ₘ W'.q) ≫ tensorμ H.q E.q H'.q E'.q := by
  simp only [Converter.pair, Converter.q_comp, Converter.q_parL, Converter.q_parR, q_leftUnitorInv,
    q_relay_mid, tensorHom_def, Category.assoc]
  rfl

/-- **Absorbing the right component.** -/
theorem pair_absorbR : (W.pair W').q = W.q ≫ (W'.absorbR H E).q := by
  rw [q_pair]
  simp only [Converter.absorbR, Converter.q_comp, Converter.q_parR, q_rightUnitorInv,
    q_relay_mid, tensorHom_def, Category.assoc, unitors_inv_equal, ← rightUnitor_inv_naturality_assoc]

/-- **Absorbing the left component.** -/
theorem pair_absorbL : (W.pair W').q = W'.q ≫ (W.absorbL H' E').q := by
  rw [q_pair]
  simp only [Converter.absorbL, Converter.q_comp, Converter.q_parL, q_leftUnitorInv,
    q_relay_mid, tensorHom_def', Category.assoc, ← leftUnitor_inv_naturality_assoc]

variable {W W'}

theorem dist_pair_left {D : Distinguisher ((H ⊕ᵢ H') ⊕ᵢ (E ⊕ᵢ E'))}
    (W₁ W₂ : Converter Interface.empty (H ⊕ᵢ E)) :
    dist D (W₁.pair W') (W₂.pair W') = dist ((W'.absorbR H E).comp D) W₁ W₂ := by
  rw [dist_q (pair_absorbR W₁ W') (pair_absorbR W₂ W'), dist_reindex]

theorem dist_pair_right {D : Distinguisher ((H ⊕ᵢ H') ⊕ᵢ (E ⊕ᵢ E'))}
    (W₁ W₂ : Converter Interface.empty (H' ⊕ᵢ E')) :
    dist D (W.pair W₁) (W.pair W₂) = dist ((W.absorbL H' E').comp D) W₁ W₂ := by
  rw [dist_q (pair_absorbL W W₁) (pair_absorbL W W₂), dist_reindex]

theorem tensorμ_natural_honest {D : Type*} [Category D] [MonoidalCategory D] [BraidedCategory D]
    {X₁ X₂ Y₁ Y₂ X₁' Y₁' : D} (f : X₁ ⟶ X₁') (f' : Y₁ ⟶ Y₁') :
    (f ▷ X₂ ⊗ₘ f' ▷ Y₂) ≫ tensorμ X₁' X₂ Y₁' Y₂ = tensorμ X₁ X₂ Y₁ Y₂ ≫ (f ⊗ₘ f') ▷ (X₂ ⊗ Y₂) := by
  simpa using tensorμ_natural f (𝟙 X₂) f' (𝟙 Y₂)

theorem tensorμ_natural_adv {D : Type*} [Category D] [MonoidalCategory D] [BraidedCategory D]
    {X₁ X₂ Y₁ Y₂ X₂' Y₂' : D} (g : X₂ ⟶ X₂') (g' : Y₂ ⟶ Y₂') :
    (X₁ ◁ g ⊗ₘ Y₁ ◁ g') ≫ tensorμ X₁ X₂' Y₁ Y₂' = tensorμ X₁ X₂ Y₁ Y₂ ≫ (X₁ ⊗ Y₁) ◁ (g ⊗ₘ g') := by
  simpa using tensorμ_natural (𝟙 X₁) g (𝟙 Y₁) g'

variable (W W')

/-- Converters on the honest halves of a pair act on its components. -/
theorem pair_comp_honest (f : Converter H K) (f' : Converter H' K') :
    ((W.pair W').comp ((f.par f').parL (E ⊕ᵢ E'))).q =
      ((W.comp (f.parL E)).pair (W'.comp (f'.parL E'))).q := by
  rw [Converter.q_comp, Converter.q_parL, Converter.q_par, q_pair, q_pair, Converter.q_comp,
    Converter.q_comp, Converter.q_parL, Converter.q_parL, ← tensorHom_comp_tensorHom, Category.assoc,
    Category.assoc, Category.assoc, tensorμ_natural_honest]
  rfl

/-- Converters on the adversarial halves of a pair act on its components. -/
theorem pair_comp_adv (g : Converter E F) (g' : Converter E' F') :
    ((W.pair W').comp (Converter.parR (H ⊕ᵢ H') (g.par g'))).q =
      ((W.comp (Converter.parR H g)).pair (W'.comp (Converter.parR H' g'))).q := by
  rw [Converter.q_comp, Converter.q_parR, Converter.q_par, q_pair, q_pair, Converter.q_comp,
    Converter.q_comp, Converter.q_parR, Converter.q_parR, ← tensorHom_comp_tensorHom, Category.assoc,
    Category.assoc, Category.assoc, tensorμ_natural_adv]
  rfl

/-- Converters on all four port groups of a pair act on its components. -/
theorem pair_comp_both (f : Converter H K) (f' : Converter H' K') (g : Converter E F)
    (g' : Converter E' F') :
    (((W.pair W').comp ((f.par f').parL (E ⊕ᵢ E'))).comp (Converter.parR (K ⊕ᵢ K') (g.par g'))).q =
      (((W.comp (f.parL E)).comp (Converter.parR K g)).pair
        ((W'.comp (f'.parL E')).comp (Converter.parR K' g'))).q := by
  rw [Converter.q_comp, pair_comp_honest, ← Converter.q_comp, pair_comp_adv]

end pair

/-! ## Constructions: monotonicity, congruence, availability from security -/

variable {HR ER HF EF Z : Interface C} {R : Converter Interface.empty (HR ⊕ᵢ ER)}
  {π π' : Converter HR HF} {F : Converter Interface.empty (HF ⊕ᵢ EF)} {βR : Converter ER Z}
  {βF : Converter EF Z} {σ σ' : Converter EF ER} {𝒟a 𝒟a' : Set (Distinguisher (HF ⊕ᵢ Z))}
  {𝒟s 𝒟s' : Set (Distinguisher (HF ⊕ᵢ ER))} {εa εa' : Err (HF ⊕ᵢ Z)} {εs εs' : Err (HF ⊕ᵢ ER)}

/-- **Fewer distinguishers, looser errors.** -/
theorem ConstructsAgainst.mono (h : ConstructsAgainst 𝒟a 𝒟s R π F βR βF σ εa εs)
    (ha : 𝒟a' ⊆ 𝒟a) (hs : 𝒟s' ⊆ 𝒟s) (hεa : ∀ D ∈ 𝒟a', εa D ≤ εa' D)
    (hεs : ∀ D ∈ 𝒟s', εs D ≤ εs' D) : ConstructsAgainst 𝒟a' 𝒟s' R π F βR βF σ εa' εs' where
  availability D hD := (h.availability D (ha hD)).trans (hεa D hD)
  security D hD := (h.security D (hs hD)).trans (hεs D hD)

/-- **Constructions are statements about `Sys C`**: they only see the protocol and the simulator up
to `≈`. -/
theorem ConstructsAgainst.of_equiv (h : ConstructsAgainst 𝒟a 𝒟s R π F βR βF σ εa εs) (hπ : π ≈ π')
    (hσ : σ ≈ σ') : ConstructsAgainst 𝒟a 𝒟s R π' F βR βF σ' εa εs where
  availability D hD := dist_le_of_q (h.availability D hD)
    (by simp [Converter.q_eq_q.2 hπ]) rfl
  security D hD := dist_le_of_q (h.security D hD)
    (by simp [Converter.q_eq_q.2 hσ]) (by simp [Converter.q_eq_q.2 hπ])

/-- **Availability from security** (Hermida–Tennent Thm 2.7, dualised, with errors). A simulator
that commutes with blocking up to `δ` — `F ; (HF ◁ (σ ; βR))` is `δ`-close to `F ; (HF ◁ βF)` —
turns security into availability: blocking is invariant under (ε-)2-cells. -/
theorem Secure.available (h : Secure 𝒟s R π F σ εs) {δ : Err (HF ⊕ᵢ Z)}
    (hβ : ∀ D ∈ 𝒟a, dist D (F.comp (Converter.parR HF (σ.comp βR))) (F.comp (Converter.parR HF βF)) ≤ δ D)
    (hD : ∀ D ∈ 𝒟a, (Converter.parR HF βR).comp D ∈ 𝒟s := by simp) :
    Available 𝒟a R π F βR βF (fun D => εs ((Converter.parR HF βR).comp D) + δ D) := fun D hD' =>
  (dist_triangle D _ ((F.comp (Converter.parR HF σ)).comp (Converter.parR HF βR)) _).trans <|
    add_le_add (by rw [dist_comm]; exact dist_le_of_reindex (h _ (hD D hD')) rfl rfl)
      (dist_le_of_q (hβ D hD') (by sysq) rfl)

/-- **Perfectly blocking-natural simulators give availability for free**: if `σ ; βR ≈ βF`, security
implies availability, with the security error at the blocked distinguisher. -/
theorem Secure.available_of_equiv (h : Secure 𝒟s R π F σ εs) (hβ : σ.comp βR ≈ βF)
    (hD : ∀ D ∈ 𝒟a, (Converter.parR HF βR).comp D ∈ 𝒟s := by simp) :
    ConstructsAgainst 𝒟a 𝒟s R π F βR βF σ (fun D => εs ((Converter.parR HF βR).comp D)) εs where
  availability := by
    have := h.available (𝒟a := 𝒟a) (δ := fun _ => 0) (fun D _ => by
      rw [dist_q (V₁ := F.comp (Converter.parR HF βF)) (by simp [Converter.q_eq_q.2 hβ]) rfl,
        dist_self]) hD
    simpa using this
  security := h

/-! ## Composing constructions -/

/-- Doing nothing constructs a resource from itself, at no cost. -/
theorem ConstructsAgainst.refl (𝒟a : Set (Distinguisher (HR ⊕ᵢ Z)))
    (𝒟s : Set (Distinguisher (HR ⊕ᵢ ER))) (R : Converter Interface.empty (HR ⊕ᵢ ER))
    (β : Converter ER Z) :
    ConstructsAgainst 𝒟a 𝒟s R (Converter.id HR) R β β (Converter.id ER) (fun _ => 0) (fun _ => 0) where
  availability D _ := (dist_q (V₁ := R.comp (Converter.parR HR β)) (by simp) rfl).trans_le
    (dist_self _ _).le
  security D _ := (dist_q (V₁ := R) (V₂ := R) (by simp) (by simp)).trans_le (dist_self _ _).le

section seq

variable {HT ET HU EU : Interface C} {T : Converter Interface.empty (HT ⊕ᵢ ET)}
  {U : Converter Interface.empty (HU ⊕ᵢ EU)} {π : Converter HR HT} {ρ : Converter HT HU}
  {σ : Converter ET ER} {βT : Converter ET Z}
  {βU : Converter EU Z} {τ : Converter EU ET} {𝒟₁a : Set (Distinguisher (HT ⊕ᵢ Z))}
  {𝒟₁s : Set (Distinguisher (HT ⊕ᵢ ER))} {𝒟₂a 𝒟a : Set (Distinguisher (HU ⊕ᵢ Z))}
  {𝒟₂s : Set (Distinguisher (HU ⊕ᵢ ET))} {𝒟s : Set (Distinguisher (HU ⊕ᵢ ER))}
  {ε₁a : Err (HT ⊕ᵢ Z)} {ε₁s : Err (HT ⊕ᵢ ER)} {ε₂a : Err (HU ⊕ᵢ Z)} {ε₂s : Err (HU ⊕ᵢ ET)}

/-- **`seq`: constructions compose, and the errors add — each at an absorbed distinguisher.**

From `R --π--> T` with simulator `σ` and `T --ρ--> U` with simulator `τ`, the stacked protocol
`π ; ρ` constructs `U` from `R`, with the composite simulator `τ ; σ` derived, not written: the
*second* step's simulator runs first. In coPara this is whiskering the first ε-2-cell by `ρ` and
composing it vertically with the second. The classes must be carried, by these absorptions, into
the classes of the steps. -/
theorem ConstructsAgainst.seq (h₁ : ConstructsAgainst 𝒟₁a 𝒟₁s R π T βR βT σ ε₁a ε₁s)
    (h₂ : ConstructsAgainst 𝒟₂a 𝒟₂s T ρ U βT βU τ ε₂a ε₂s)
    (ca : ∀ D ∈ 𝒟a, (ρ.parL Z).comp D ∈ 𝒟₁a ∧ D ∈ 𝒟₂a := by simp)
    (cs : ∀ D ∈ 𝒟s, (ρ.parL ER).comp D ∈ 𝒟₁s ∧ (Converter.parR HU σ).comp D ∈ 𝒟₂s := by simp) :
    ConstructsAgainst 𝒟a 𝒟s R (π.comp ρ) U βR βU (τ.comp σ)
      (fun D => ε₁a ((ρ.parL Z).comp D) + ε₂a D)
      (fun D => ε₁s ((ρ.parL ER).comp D) + ε₂s ((Converter.parR HU σ).comp D)) where
  availability D hD :=
    (dist_triangle D _ ((T.comp (Converter.parR HT βT)).comp (ρ.parL Z)) _).trans <| add_le_add
      (dist_le_of_reindex (h₁.availability _ (ca D hD).1) (by sysq) rfl)
      (dist_le_of_q (h₂.availability D (ca D hD).2) (by sysq) rfl)
  security D hD :=
    (dist_triangle D _ ((T.comp (Converter.parR HT σ)).comp (ρ.parL ER)) _).trans <|
      (add_comm _ _).trans_le <| add_le_add
        (dist_le_of_reindex (h₁.security _ (cs D hD).1) rfl (by sysq))
        (dist_le_of_reindex (h₂.security _ (cs D hD).2) (by sysq) (by sysq))

end seq

section par

variable {HX EX HY EY HX' EX' HY' EY' Z' : Interface C} {X : Converter Interface.empty (HX ⊕ᵢ EX)}
  {Y : Converter Interface.empty (HY ⊕ᵢ EY)} {X' : Converter Interface.empty (HX' ⊕ᵢ EX')}
  {Y' : Converter Interface.empty (HY' ⊕ᵢ EY')} {π : Converter HX HY} {π' : Converter HX' HY'}
  {βX : Converter EX Z} {βY : Converter EY Z} {βX' : Converter EX' Z'} {βY' : Converter EY' Z'}
  {σ : Converter EY EX} {σ' : Converter EY' EX'}
  {𝒟₁a : Set (Distinguisher (HY ⊕ᵢ Z))} {𝒟₁s : Set (Distinguisher (HY ⊕ᵢ EX))}
  {𝒟₂a : Set (Distinguisher (HY' ⊕ᵢ Z'))} {𝒟₂s : Set (Distinguisher (HY' ⊕ᵢ EX'))}
  {𝒟a : Set (Distinguisher ((HY ⊕ᵢ HY') ⊕ᵢ (Z ⊕ᵢ Z')))}
  {𝒟s : Set (Distinguisher ((HY ⊕ᵢ HY') ⊕ᵢ (EX ⊕ᵢ EX')))}
  {ε₁a : Err (HY ⊕ᵢ Z)} {ε₁s : Err (HY ⊕ᵢ EX)} {ε₂a : Err (HY' ⊕ᵢ Z')} {ε₂s : Err (HY' ⊕ᵢ EX')}

/-- **`par`: constructions side by side.** Each step's error is evaluated at the distinguisher with
the *other component's world at that point of the hybrid* absorbed: the right component is swapped
first, while the left is in its ideal world; then the left, while the right is in its real world.
Each component's class must contain the composite's distinguishers with that world absorbed. -/
theorem ConstructsAgainst.par (h₁ : ConstructsAgainst 𝒟₁a 𝒟₁s X π Y βX βY σ ε₁a ε₁s)
    (h₂ : ConstructsAgainst 𝒟₂a 𝒟₂s X' π' Y' βX' βY' σ' ε₂a ε₂s)
    (ca : ∀ D ∈ 𝒟a,
      (((X'.comp (π'.parL EX')).comp (Converter.parR HY' βX')).absorbR HY Z).comp D ∈ 𝒟₁a ∧
      ((Y.comp (Converter.parR HY βY)).absorbL HY' Z').comp D ∈ 𝒟₂a := by simp)
    (cs : ∀ D ∈ 𝒟s, ((X'.comp (π'.parL EX')).absorbR HY EX).comp D ∈ 𝒟₁s ∧
      ((Y.comp (Converter.parR HY σ)).absorbL HY' EX').comp D ∈ 𝒟₂s := by simp) :
    ConstructsAgainst 𝒟a 𝒟s (X.pair X') (π.par π') (Y.pair Y') (βX.par βX') (βY.par βY') (σ.par σ')
      (fun D => ε₁a ((((X'.comp (π'.parL EX')).comp (Converter.parR HY' βX')).absorbR HY Z).comp D) +
        ε₂a (((Y.comp (Converter.parR HY βY)).absorbL HY' Z').comp D))
      (fun D => ε₁s (((X'.comp (π'.parL EX')).absorbR HY EX).comp D) +
        ε₂s (((Y.comp (Converter.parR HY σ)).absorbL HY' EX').comp D)) where
  availability D hD := by
    rw [dist_q (pair_comp_both _ _ _ _ _ _) (pair_comp_adv _ _ _ _)]
    calc _ ≤ _ := dist_triangle D _
          ((Y.comp (Converter.parR HY βY)).pair ((X'.comp (π'.parL EX')).comp (Converter.parR HY' βX'))) _
      _ = _ := by rw [dist_pair_left, dist_pair_right]
      _ ≤ _ := add_le_add (h₁.availability _ (ca D hD).1) (h₂.availability _ (ca D hD).2)
  security D hD := by
    rw [dist_q (pair_comp_adv _ _ _ _) (pair_comp_honest _ _ _ _)]
    calc _ ≤ _ := dist_triangle D _ ((Y.comp (Converter.parR HY σ)).pair (X'.comp (π'.parL EX'))) _
      _ = _ := by rw [dist_pair_right, dist_pair_left]
      _ ≤ _ := by
        rw [add_comm]; exact add_le_add (h₁.security _ (cs D hD).1) (h₂.security _ (cs D hD).2)

variable {H' E' : Interface C}

/-- **`frame`: a construction stays valid beside an untouched resource `W`.** The error is the
step's own, at the distinguisher with `W` absorbed. -/
theorem ConstructsAgainst.frame (h : ConstructsAgainst 𝒟₁a 𝒟₁s X π Y βX βY σ ε₁a ε₁s)
    (W : Converter Interface.empty (H' ⊕ᵢ E')) (βW : Converter E' Z')
    {𝒟a : Set (Distinguisher ((HY ⊕ᵢ H') ⊕ᵢ (Z ⊕ᵢ Z')))}
    {𝒟s : Set (Distinguisher ((HY ⊕ᵢ H') ⊕ᵢ (EX ⊕ᵢ E')))}
    (ca : ∀ D ∈ 𝒟a, (((W.comp ((Converter.id H').parL E')).comp
      (Converter.parR H' βW)).absorbR HY Z).comp D ∈ 𝒟₁a := by simp)
    (cs : ∀ D ∈ 𝒟s, ((W.comp ((Converter.id H').parL E')).absorbR HY EX).comp D ∈ 𝒟₁s := by simp) :
    ConstructsAgainst 𝒟a 𝒟s (X.pair W) (π.par (Converter.id H')) (Y.pair W) (βX.par βW) (βY.par βW)
      (σ.par (Converter.id E'))
      (fun D => ε₁a ((((W.comp ((Converter.id H').parL E')).comp
        (Converter.parR H' βW)).absorbR HY Z).comp D))
      (fun D => ε₁s (((W.comp ((Converter.id H').parL E')).absorbR HY EX).comp D)) :=
  (h.par (ConstructsAgainst.refl Set.univ Set.univ W βW) (fun D hD => ⟨ca D hD, trivial⟩)
    (fun D hD => ⟨cs D hD, trivial⟩)).mono subset_rfl subset_rfl (fun _ _ => by simp)
    (fun _ _ => by simp)

end par

end AC
