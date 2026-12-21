import ColdStartV13.PhysicalLengthReplay

namespace ColdStartV13.VisitFinalNativeNoiseLift
open Real MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.PhysicalLengthReplay
open ColdStartV13.ComparisonLengthContinuous ColdStartV13.ComparisonMomentStep
open ColdStartV13.ComparisonTableTree ColdStartV13.ScheduledComparisonLaw
noncomputable section
variable {d : ℕ} {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
local notation "X" => Space d
local notation "Γ" => stdGaussian X

def output (x : X) (b θ : ℝ) (z : X×(X×X)) : X×X :=
  (x+b • (z.1+z.2.1),(√(1+θ))⁻¹ • (z.1+√θ • z.2.2))

/-- Exactly the Step75 read of the fixed-length momentum impulse on
its own raw source plus separately independent position and refresh. -/
def read (μ : Measure Ω) (A : Ω→X) (x : X) (b θ : ℝ) : Measure (X×X) :=
  ((μ.prod Γ).prod Γ).map (fun z=>output x b θ (A z.1.1,z.1.2,z.2))

theorem output_measurable (x : X) (b θ : ℝ) : Measurable (output x b θ) := by
  unfold output
  fun_prop

theorem read_congr (μ : Measure Ω) [SFinite μ] {A B : Ω→X}
    (h : A=ᵐ[μ] B) (x : X) (b θ : ℝ) : read μ A x b θ=read μ B x b θ := by
  unfold read
  apply Measure.map_congr
  have hF : Measure.QuasiMeasurePreserving (fun w : (Ω×X)×X=>w.1.1) ((μ.prod Γ).prod Γ) μ :=
    Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_fst
  filter_upwards [hF.ae_eq_comp h] with w hw
  change A w.1.1=B w.1.1 at hw
  rw [hw]

theorem read_measurable (μ : Measure Ω) [SFinite μ] {A : Ω→X} (hA : Measurable A)
    (x : X) (b θ : ℝ) :
    read μ A x b θ=((μ.map A).prod ((Γ).prod Γ)).map (output x b θ) := by
  let s : (Ω×X)×X ≃ᵐ Ω×(X×X) := MeasurableEquiv.prodAssoc
  let M := Prod.map A (id : X×X→X×X)
  have hM : Measurable M := hA.prodMap measurable_id
  have hS : (((μ.prod Γ).prod Γ).map s)=μ.prod ((Γ).prod Γ) := Measure.prodAssoc_prod
  unfold read
  change (((μ.prod Γ).prod Γ).map (output x b θ ∘ (M ∘ s))) = _
  rw [←Measure.map_id (μ:=(Γ).prod Γ),Measure.map_prod_map _ _ hA measurable_id]
  rw [Measure.map_map (output_measurable x b θ) hM,←hS,
    Measure.map_map ((output_measurable x b θ).comp hM) s.measurable]; rfl

/-- Attaching the two independent named Gaussian noises preserves
the exact equality of fixed-input momentum output laws. -/
theorem read_of_same_law (μ : Measure Ω) [SFinite μ] (ν : Measure Ω') [SFinite ν]
    {A : Ω→X} {B : Ω'→X} (hA : AEMeasurable A μ) (hB : Measurable B)
    (h : μ.map A=ν.map B) (x : X) (b θ : ℝ) :
    read μ A x b θ=read ν B x b θ := by
  rw [read_congr μ hA.ae_eq_mk,read_measurable μ hA.measurable_mk,
    read_measurable ν hB,←Measure.map_congr hA.ae_eq_mk,h]

/-- The ideal fixed-length next state is exactly this same two-noise
read attached to its existing canonical comparison impulse. -/
theorem ideal_read {p : ℕ} {q L : ℝ} (F : Frame p q L X) (n : ℕ) (θ s : ℝ) (x P : X) :
    read (baseLaw p (n+1) d) (fun w=>impulseAtLength F n s ((x,P),w)) x (s/2) θ =
      (innovationLaw p n d).map (fun w=>physicalAtLength F n θ (s,(x,P),w)) := by
  let ν := baseLaw p (n+1) d
  let f := fun w : NoiseBlock p (n+1) d=>impulseAtLength F n s ((x,P),w)
  have hf : Measurable f :=
    (impulseAtLength_continuous F n).measurable.comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  rw [read_measurable ν hf]
  change ((ν.map f).prod ((Γ).prod Γ)).map (output x (s/2) θ)=_
  rw [←Measure.map_id (μ:=(Γ).prod Γ),Measure.map_prod_map _ _ hf measurable_id,
    Measure.map_map (output_measurable x (s/2) θ) (hf.prodMap measurable_id)]
  congr 1
  funext w
  change output x (s/2) θ (f w.1,w.2) = physicalAtLength F n θ (s,(x,P),w)
  simp only [output,physicalAtLength,physicalNoises,beforeNoise,f,smul_add,add_assoc]

end
end ColdStartV13.VisitFinalNativeNoiseLift
#print axioms ColdStartV13.VisitFinalNativeNoiseLift.read_of_same_law
#print axioms ColdStartV13.VisitFinalNativeNoiseLift.ideal_read
