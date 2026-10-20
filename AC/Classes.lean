/-
# §6 Restricted distinguishers

Security against a **class** `𝒟` of distinguishers — for instance the efficient ones — needs no new
definition. Errors are already functions of the distinguisher (D-20), and a distance is at most `1`,
so "ε-close for every `D ∈ 𝒟`" is the error function that is `ε` on `𝒟` and `1` elsewhere
(`restrictErr`).

The core never says what "efficient" means. A composition theorem against classes holds whenever the
classes are **closed under the absorptions** its proof performs: in `seq`, absorbing the second
protocol (`ρ ▷ Z`, `ρ ▷ ER`) or the first simulator (`HU ◁ σ`) into the distinguisher; in `par`,
absorbing the other component's world. These closure hypotheses are exactly where a complexity
notion enters — "an efficient distinguisher composed with an efficient system is efficient" — and an
instance package (classical, quantum) discharges them for its own notion of efficiency.
-/
import AC.Security

universe v u

namespace AC

open CategoryTheory MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [Model C]
variable {P : Interface C}

open Classical in
/-- The error `ε` on the class `𝒟`, and the trivial error `1` outside it. -/
noncomputable def restrictErr (𝒟 : Converter P Interface.verdict → Prop)
    (ε : Converter P Interface.verdict → ℝ) : Converter P Interface.verdict → ℝ :=
  fun D => if 𝒟 D then ε D else 1

/-- A bound by a restricted error is a bound on the class, for anything bounded by `1`. -/
theorem le_restrictErr_iff {𝒟 : Converter P Interface.verdict → Prop}
    {ε f : Converter P Interface.verdict → ℝ} (hf : ∀ D, f D ≤ 1) :
    (∀ D, f D ≤ restrictErr 𝒟 ε D) ↔ ∀ D, 𝒟 D → f D ≤ ε D := by
  refine ⟨fun h D hD => by simpa [restrictErr, hD] using h D, fun h D => ?_⟩
  by_cases hD : 𝒟 D
  · simpa [restrictErr, hD] using h D hD
  · simpa [restrictErr, hD] using hf D

variable {HR ER HF EF Z : Interface C}

/-- **Construction against classes of distinguishers**: availability against `𝒟a`, security
against `𝒟s`. -/
def ConstructsAgainst (𝒟a : Converter (HF ⊕ᵢ Z) Interface.verdict → Prop)
    (𝒟s : Converter (HF ⊕ᵢ ER) Interface.verdict → Prop)
    (R : Converter Interface.empty (HR ⊕ᵢ ER)) (π : Converter HR HF)
    (F : Converter Interface.empty (HF ⊕ᵢ EF)) (βR : Converter ER Z) (βF : Converter EF Z)
    (σ : Converter EF ER) (εa : Converter (HF ⊕ᵢ Z) Interface.verdict → ℝ)
    (εs : Converter (HF ⊕ᵢ ER) Interface.verdict → ℝ) : Prop :=
  Constructs R π F βR βF σ (restrictErr 𝒟a εa) (restrictErr 𝒟s εs)

/-- Unfolded: the bounds hold for the distinguishers of the classes. -/
theorem constructsAgainst_iff {𝒟a : Converter (HF ⊕ᵢ Z) Interface.verdict → Prop}
    {𝒟s : Converter (HF ⊕ᵢ ER) Interface.verdict → Prop}
    {R : Converter Interface.empty (HR ⊕ᵢ ER)} {π : Converter HR HF}
    {F : Converter Interface.empty (HF ⊕ᵢ EF)} {βR : Converter ER Z} {βF : Converter EF Z}
    {σ : Converter EF ER} {εa : Converter (HF ⊕ᵢ Z) Interface.verdict → ℝ}
    {εs : Converter (HF ⊕ᵢ ER) Interface.verdict → ℝ} :
    ConstructsAgainst 𝒟a 𝒟s R π F βR βF σ εa εs ↔
      (∀ D, 𝒟a D → dist D ((R.comp (π.parL ER)).comp (Converter.parR HF βR))
        (F.comp (Converter.parR HF βF)) ≤ εa D) ∧
      (∀ D, 𝒟s D → dist D (F.comp (Converter.parR HF σ)) (R.comp (π.parL ER)) ≤ εs D) := by
  rw [ConstructsAgainst, ← le_restrictErr_iff (fun D => dist_le_one D _ _),
    ← le_restrictErr_iff (fun D => dist_le_one D _ _)]
  exact ⟨fun h => ⟨h.availability, h.security⟩, fun h => ⟨h.1, h.2⟩⟩

/-- Against all distinguishers, a construction against classes is a construction. -/
theorem constructsAgainst_top {R : Converter Interface.empty (HR ⊕ᵢ ER)} {π : Converter HR HF}
    {F : Converter Interface.empty (HF ⊕ᵢ EF)} {βR : Converter ER Z} {βF : Converter EF Z}
    {σ : Converter EF ER} {εa : Converter (HF ⊕ᵢ Z) Interface.verdict → ℝ}
    {εs : Converter (HF ⊕ᵢ ER) Interface.verdict → ℝ} :
    ConstructsAgainst (fun _ => True) (fun _ => True) R π F βR βF σ εa εs ↔
      Constructs R π F βR βF σ εa εs := by
  rw [constructsAgainst_iff]
  exact ⟨fun h => ⟨fun D => h.1 D trivial, fun D => h.2 D trivial⟩,
    fun h => ⟨fun D _ => h.availability D, fun D _ => h.security D⟩⟩

variable {HT ET HU EU : Interface C}

/-- **`seq` against classes**: the classes of the composite must be carried, by the absorptions of
the proof of `seq`, into the classes of the steps. -/
theorem ConstructsAgainst.seq {R : Converter Interface.empty (HR ⊕ᵢ ER)}
    {T : Converter Interface.empty (HT ⊕ᵢ ET)} {U : Converter Interface.empty (HU ⊕ᵢ EU)}
    {π : Converter HR HT} {ρ : Converter HT HU}
    {βR : Converter ER Z} {βT : Converter ET Z} {βU : Converter EU Z}
    {σ : Converter ET ER} {τ : Converter EU ET}
    {𝒟₁a : Converter (HT ⊕ᵢ Z) Interface.verdict → Prop}
    {𝒟₁s : Converter (HT ⊕ᵢ ER) Interface.verdict → Prop}
    {𝒟₂a : Converter (HU ⊕ᵢ Z) Interface.verdict → Prop}
    {𝒟₂s : Converter (HU ⊕ᵢ ET) Interface.verdict → Prop}
    {𝒟a : Converter (HU ⊕ᵢ Z) Interface.verdict → Prop}
    {𝒟s : Converter (HU ⊕ᵢ ER) Interface.verdict → Prop}
    {ε₁a : Converter (HT ⊕ᵢ Z) Interface.verdict → ℝ} {ε₁s : Converter (HT ⊕ᵢ ER) Interface.verdict → ℝ}
    {ε₂a : Converter (HU ⊕ᵢ Z) Interface.verdict → ℝ} {ε₂s : Converter (HU ⊕ᵢ ET) Interface.verdict → ℝ}
    (h₁ : ConstructsAgainst 𝒟₁a 𝒟₁s R π T βR βT σ ε₁a ε₁s)
    (h₂ : ConstructsAgainst 𝒟₂a 𝒟₂s T ρ U βT βU τ ε₂a ε₂s)
    (ca : ∀ D, 𝒟a D → 𝒟₁a ((ρ.parL Z).comp D) ∧ 𝒟₂a D)
    (cs : ∀ D, 𝒟s D → 𝒟₁s ((ρ.parL ER).comp D) ∧ 𝒟₂s ((Converter.parR HU σ).comp D)) :
    ConstructsAgainst 𝒟a 𝒟s R (π.comp ρ) U βR βU (τ.comp σ)
      (fun D => ε₁a ((ρ.parL Z).comp D) + ε₂a D)
      (fun D => ε₁s ((ρ.parL ER).comp D) + ε₂s ((Converter.parR HU σ).comp D)) := by
  have h := Constructs.seq h₁ h₂
  refine constructsAgainst_iff.2 ⟨fun D hD => ?_, fun D hD => ?_⟩
  · have := h.availability D
    simpa [restrictErr, (ca D hD).1, (ca D hD).2] using this
  · have := h.security D
    simpa [restrictErr, (cs D hD).1, (cs D hD).2] using this

section par

variable {HX EX HY EY HX' EX' HY' EY' Z' : Interface C}

/-- **`par` against classes**: each component's class must contain the distinguishers of the
composite's class with the other component's world absorbed. -/
theorem ConstructsAgainst.par {X : Converter Interface.empty (HX ⊕ᵢ EX)}
    {Y : Converter Interface.empty (HY ⊕ᵢ EY)} {X' : Converter Interface.empty (HX' ⊕ᵢ EX')}
    {Y' : Converter Interface.empty (HY' ⊕ᵢ EY')} {π : Converter HX HY} {π' : Converter HX' HY'}
    {βX : Converter EX Z} {βY : Converter EY Z} {βX' : Converter EX' Z'} {βY' : Converter EY' Z'}
    {σ : Converter EY EX} {σ' : Converter EY' EX'}
    {𝒟₁a : Converter (HY ⊕ᵢ Z) Interface.verdict → Prop}
    {𝒟₁s : Converter (HY ⊕ᵢ EX) Interface.verdict → Prop}
    {𝒟₂a : Converter (HY' ⊕ᵢ Z') Interface.verdict → Prop}
    {𝒟₂s : Converter (HY' ⊕ᵢ EX') Interface.verdict → Prop}
    {𝒟a : Converter ((HY ⊕ᵢ HY') ⊕ᵢ (Z ⊕ᵢ Z')) Interface.verdict → Prop}
    {𝒟s : Converter ((HY ⊕ᵢ HY') ⊕ᵢ (EX ⊕ᵢ EX')) Interface.verdict → Prop}
    {ε₁a : Converter (HY ⊕ᵢ Z) Interface.verdict → ℝ} {ε₁s : Converter (HY ⊕ᵢ EX) Interface.verdict → ℝ}
    {ε₂a : Converter (HY' ⊕ᵢ Z') Interface.verdict → ℝ}
    {ε₂s : Converter (HY' ⊕ᵢ EX') Interface.verdict → ℝ}
    (h₁ : ConstructsAgainst 𝒟₁a 𝒟₁s X π Y βX βY σ ε₁a ε₁s)
    (h₂ : ConstructsAgainst 𝒟₂a 𝒟₂s X' π' Y' βX' βY' σ' ε₂a ε₂s)
    (ca : ∀ D, 𝒟a D →
      𝒟₁a ((((X'.comp (π'.parL EX')).comp (Converter.parR HY' βX')).absorbR HY Z).comp D) ∧
      𝒟₂a (((Y.comp (Converter.parR HY βY)).absorbL HY' Z').comp D))
    (cs : ∀ D, 𝒟s D →
      𝒟₁s (((X'.comp (π'.parL EX')).absorbR HY EX).comp D) ∧
      𝒟₂s (((Y.comp (Converter.parR HY σ)).absorbL HY' EX').comp D)) :
    ConstructsAgainst 𝒟a 𝒟s (X.pair X') (π.par π') (Y.pair Y') (βX.par βX') (βY.par βY') (σ.par σ')
      (fun D => ε₁a ((((X'.comp (π'.parL EX')).comp (Converter.parR HY' βX')).absorbR HY Z).comp D) +
        ε₂a (((Y.comp (Converter.parR HY βY)).absorbL HY' Z').comp D))
      (fun D => ε₁s (((X'.comp (π'.parL EX')).absorbR HY EX).comp D) +
        ε₂s (((Y.comp (Converter.parR HY σ)).absorbL HY' EX').comp D)) := by
  have h := Constructs.par h₁ h₂
  refine constructsAgainst_iff.2 ⟨fun D hD => ?_, fun D hD => ?_⟩
  · have := h.availability D
    simpa [restrictErr, (ca D hD).1, (ca D hD).2] using this
  · have := h.security D
    simpa [restrictErr, (cs D hD).1, (cs D hD).2] using this

end par

end AC
