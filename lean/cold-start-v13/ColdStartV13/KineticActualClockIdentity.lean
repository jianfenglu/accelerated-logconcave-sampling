import ColdStartV13.StandardAxiomAudit
import ColdStartV13.KineticNextCurrent
import ColdStartV13.KineticReferencePair

/-! The exact shift of the kinetic clock between successive physical phase laws. -/
namespace ColdStartV13.KineticActualClockIdentity
open MeasureTheory ProbabilityTheory InnerProductSpace Filter
open ColdStartV13.KineticVariance ColdStartV13.KineticVarianceCurrent
open ColdStartV13.KineticReferencePair ColdStartV13.KineticOutgoingReplay ColdStartV13.KineticNextCurrent
open ColdStartV13.KineticNextClock
open scoped ENNReal ProbabilityTheory MeasureTheory RealInnerProductSpace
noncomputable section
variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The observations from an arbitrary actual phase realization are
exactly the shared-noise endpoint law of the shifted input phase. -/
theorem actual_endpoint_pair_eq (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X W : Ω→E} (hX : Measurable X) (hW : Measurable W)
    (b u : ℝ) :
    let v := u+b^2
    let σ := μ.prod (stdGaussian E)
    let Λ := μ.map (fun z => (X z+b • W z,W z))
    let B := observe X v
    let Z := fun z : Ω×E => B z+b • W z.1
    σ.map (fun z => (Z z,B z)) = endpointLaw Λ b u := by
  dsimp only
  let v := u+b^2
  let σ := μ.prod (stdGaussian E)
  let L := fun z => (X z+b • W z,W z)
  have hL : Measurable L := by unfold L; fun_prop
  let Λ := μ.map L
  let B := observe X v
  let Z := fun z : Ω×E => B z+b • W z.1
  let F := fun z : (E×E)×E =>
    (z.1.1+Real.sqrt v • z.2, z.1.1+Real.sqrt v • z.2-b • z.1.2)
  have hF : Measurable F := by unfold F; fun_prop
  have hProd : Λ.prod (stdGaussian E) = σ.map (Prod.map L id) := by
    simpa only [Λ,σ,Measure.map_id] using (Measure.map_prod_map μ (stdGaussian E) hL measurable_id)
  change σ.map (fun z => (Z z,B z)) = (Λ.prod (stdGaussian E)).map F
  rw [hProd,Measure.map_map hF (hL.prodMap measurable_id)]
  congr 1
  funext z
  change (X z.1+Real.sqrt v • z.2+b • W z.1,X z.1+Real.sqrt v • z.2) =
    (X z.1+b • W z.1+Real.sqrt v • z.2,X z.1+b • W z.1+Real.sqrt v • z.2-b • W z.1)
  congr 1 <;> abel

/-- The fixed-fibre output in the entropy comparison uses one position
Gaussian of variance u+b², but it is exactly the u-clock current of
the next physical phase, which first evolves with the physical b²
Gaussian and an independent refresh. The same chosen transport
kernel on the same next history is used on both sides. -/
theorem actual_outgoing_clock_eq (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X W : Ω→E} (hX : Measurable X) (hW : Measurable W) (hWL : MemLp W 2 μ)
    {b u : ℝ} (hb : 0 < b) (hu : 0 ≤ u) (ξ ell : ℝ)
    (C : Kernel (ℝ×E) E) [IsMarkovKernel C] :
    let v := u+b^2
    let σ := μ.prod (stdGaussian E)
    let B := observe X v
    let Z := fun z : Ω×E => B z+b • W z.1
    let hZ : Measurable Z := by unfold Z B observe; fun_prop
    let Λ := μ.map (fun z => (X z+b • W z,W z))
    let ν := refreshedPhaseLaw Λ b ξ
    let K := C.comap (fun x : E => (u,x)) measurable_prodMk_left
    let Z' := fun z : (E×E)×E => observe (id : E→E) u (z.1.1,z.2)
    let hZ' : Measurable Z' := by unfold Z' observe; fun_prop
    let M' := (ν.prod (stdGaussian E)) ⊗ₘ K.comap Z' hZ'
    let M := σ ⊗ₘ K.comap Z hZ
    MemLp (fun z : ((E×E)×E)×E => Z' z.1-z.2) 2 M' →
    (∫ z : ((Ω×E)×E)×E, inner ℝ (Z z.1.1-z.1.2)
        (refresh ξ • (W z.1.1.1+Real.sqrt ξ • z.2)) ∂(M.prod (stdGaussian E)))/ell =
      clockCurrent ν Prod.fst Prod.snd C ell u := by
  dsimp only
  let γ := stdGaussian E
  let v := u+b^2
  let σ := μ.prod γ
  let L := fun z => (X z+b • W z,W z)
  have hL : Measurable L := by unfold L; fun_prop
  let Λ := μ.map L
  let : IsProbabilityMeasure Λ :=
    (Measure.isProbabilityMeasure_map_iff hL.aemeasurable).mpr inferInstance
  let B := observe X v
  let Z := fun z : Ω×E => B z+b • W z.1
  have hB : Measurable B := by unfold B observe; fun_prop
  have hZ : Measurable Z := by unfold Z; fun_prop
  let ν := refreshedPhaseLaw Λ b ξ
  let K := C.comap (fun x : E => (u,x)) measurable_prodMk_left
  let Z' := fun z : (E×E)×E => observe (id : E→E) u (z.1.1,z.2)
  have hZ' : Measurable Z' := by unfold Z' observe; fun_prop
  let M' := (ν.prod γ) ⊗ₘ K.comap Z' hZ'
  let M := σ ⊗ₘ K.comap Z hZ
  change MemLp (fun z : ((E×E)×E)×E => Z' z.1-z.2) 2 M' →
    (∫ z : ((Ω×E)×E)×E, inner ℝ (Z z.1.1-z.1.2)
      (refresh ξ • (W z.1.1.1+Real.sqrt ξ • z.2)) ∂(M.prod γ))/ell =
    clockCurrent ν Prod.fst Prod.snd C ell u
  intro hD
  have hPair := actual_endpoint_pair_eq μ hX hW b u
  change σ.map (fun z => (Z z,B z)) = endpointLaw Λ b u at hPair
  have hW₀ : MemLp (Prod.snd : E×E→E) 2 Λ :=
    (memLp_map_measure_iff measurable_snd.stronglyMeasurable.aestronglyMeasurable hL.aemeasurable).2 hWL
  let Z₁ := fun z : (E×E)×E => z.1.1+Real.sqrt (u+b^2) • z.2
  let B₁ := fun z : (E×E)×E => Z₁ z-b • z.1.2
  have hZ₁ : Measurable Z₁ := by unfold Z₁; fun_prop
  have hB₁ : Measurable B₁ := by unfold B₁; fun_prop
  have hShear : ∀ z : Ω×E, Z z-B z = b • W z.1 := by intro z; unfold Z; abel
  have hShear₁ : ∀ z : (E×E)×E, Z₁ z-B₁ z = b • z.1.2 := by intro z; unfold B₁; abel
  have hM := outgoing_current_of_endpoint_law σ hZ hB hb hShear K ξ
  have hM₁ := outgoing_current_of_endpoint_law (Λ.prod γ) hZ₁ hB₁ hb hShear₁ K ξ
  dsimp only at hM hM₁
  rw [hPair] at hM
  have hEq := hM.trans hM₁.symm
  rw [hEq]
  exact physical_outgoing_eq_next_clock Λ hW₀ hb hu ξ ell C hD

/-- The incoming term in the actual fibre estimate is exactly the
parameterized current on the unchanged input phase law. -/
theorem actual_incoming_clock_eq (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X P : Ω→E} (hX : Measurable X) (hPL : MemLp P 2 μ)
    (C : Kernel (ℝ×E) E) [IsMarkovKernel C] (ell v : ℝ) :
    let σ := μ.prod (stdGaussian E)
    let B := observe X v
    let hB : Measurable B := by unfold B observe; fun_prop
    let K := C.comap (fun x : E => (v,x)) measurable_prodMk_left
    let M := σ ⊗ₘ K.comap B hB
    MemLp (fun z : (Ω×E)×E => B z.1-z.2) 2 M →
      (∫ z : (Ω×E)×E, inner ℝ (B z.1-z.2) (P z.1.1) ∂M)/ell =
      clockCurrent μ X P C ell v := by
  dsimp only
  let σ := μ.prod (stdGaussian E)
  let B := observe X v
  have hB : Measurable B := by unfold B observe; fun_prop
  let K := C.comap (fun x : E => (v,x)) measurable_prodMk_left
  let M := σ ⊗ₘ K.comap B hB
  let d := fun z : (Ω×E)×E => B z.1-z.2
  let p := fun z : (Ω×E)×E => P z.1.1
  change MemLp d 2 M → _
  intro hd
  have hp : MemLp p 2 M := (hPL.comp_fst (stdGaussian E)).comp_measurePreserving
    ⟨measurable_fst,Measure.fst_compProd σ (K.comap B hB)⟩
  have hi : Integrable (fun z => inner ℝ (d z) (p z)) M :=
    (L2.integrable_inner (𝕜:=ℝ) (hd.toLp d) (hp.toLp p)).congr
      ((hd.coeFn_toLp.and hp.coeFn_toLp).mono fun z ⟨hz,hz'⟩ => by
        change inner ℝ (hd.toLp d z) (hp.toLp p z) = _
        rw [hz,hz'])
  change (∫ z, inner ℝ (d z) (p z) ∂M)/ell = _
  rw [Measure.integral_compProd hi]
  rfl

end
end ColdStartV13.KineticActualClockIdentity

#print axioms ColdStartV13.KineticActualClockIdentity.actual_outgoing_clock_eq

#print axioms ColdStartV13.KineticActualClockIdentity.actual_incoming_clock_eq

#assert_standard_axioms ColdStartV13.KineticActualClockIdentity.actual_endpoint_pair_eq
#assert_standard_axioms ColdStartV13.KineticActualClockIdentity.actual_outgoing_clock_eq
#assert_standard_axioms ColdStartV13.KineticActualClockIdentity.actual_incoming_clock_eq
