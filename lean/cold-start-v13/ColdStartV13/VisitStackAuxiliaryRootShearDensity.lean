import ColdStartV13.VisitStackAuxiliaryRootShear
import Mathlib.MeasureTheory.Group.Prod

namespace ColdStartV13.VisitStackAuxiliaryRootShearDensity
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitNativeTraceRead ColdStartV13.VisitTriangularTrace
open ColdStartV13.VisitStackScaledPath ColdStartV13.VisitStackFullSourceLaw
open ColdStartV13.VisitStackAuxiliaryRootShear ColdStartV13.VisitComplementDensity
open ColdStartV13.RelativeDeBruijn ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitStackConditionalReference
noncomputable section
variable {d m : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace m d
local notation "S" => State d m

def shear (j : Fin m) (t : ℝ) : S≃ᵐS where
  toFun y := (y.1+t • readBlock j y.2,y.2)
  invFun := unshear j t
  left_inv y := by
    change unshear j t (y.1+t • readBlock j y.2,y.2)=y
    rw [unshear_apply]; simp
  right_inv y := by
    change ((unshear j t y).1+t • readBlock j (unshear j t y).2,(unshear j t y).2)=y
    rw [unshear_apply]; simp
  measurable_toFun := by
    change Measurable (fun y : S=>(y.1+t • readBlock j y.2,y.2))
    fun_prop
  measurable_invFun := (unshear j t).continuous.measurable

theorem haar (j : Fin m) (t : ℝ) :
    MeasurePreserving (shear (d:=d) j t) (vol d m) (vol d m) := by
  let V : Measure X := volume
  let A₀ : Measure A := volume
  let b : A→X := fun q=>t • readBlock j q
  have hb : Measurable b := by unfold b;fun_prop
  have hm : Measurable (Function.uncurry (fun q : A=>fun x : X=>x+b q)) :=
    measurable_snd.add (hb.comp measurable_fst)
  have hS : MeasurePreserving (fun z : A×X=>(z.1,z.2+b z.1)) (A₀.prod V) (A₀.prod V) :=
    (MeasurePreserving.id A₀).skew_product hm (ae_of_all A₀ (fun q=>(measurePreserving_add_right V (b q)).map_eq))
  exact (Measure.measurePreserving_swap (μ:=A₀) (ν:=V)).comp
    (hS.comp (Measure.measurePreserving_swap (μ:=V) (ν:=A₀)))

theorem map_density {Γ : Measure S} {f : S→ℝ} (hΓ : Γ=densityLaw (vol d m) f)
    (hf : Measurable f) (j : Fin m) (t : ℝ) :
    Γ.map (shear j t)=densityLaw (vol d m) (f ∘ unshear j t) := by
  let T := shear (d:=d) j t
  have ht : MeasurePreserving T (vol d m) (vol d m) := haar (d:=d) j t
  rw [hΓ]
  ext1 a ha
  rw [Measure.map_apply T.measurable ha]
  unfold densityLaw
  rw [withDensity_apply _ (T.measurable ha),withDensity_apply _ ha]
  have H := ht.setLIntegral_comp_preimage ha (f:=fun z=>ENNReal.ofReal (f (T.symm z)))
    (ENNReal.measurable_ofReal.comp (hf.comp T.symm.measurable))
  change (∫⁻ z in T ⁻¹' a,ENNReal.ofReal (f z) ∂vol d m)=
    ∫⁻ z in a,ENNReal.ofReal (f (T.symm z)) ∂vol d m
  simpa only [MeasurableEquiv.symm_apply_apply] using H

/-- Actual root-only output density and terminal relative reference
on the same input measure. Derivatives of this exact density at
fixed Y are computed by the literal root shear, not an approximation. -/
theorem actual (ν : Measure X) [IsProbabilityMeasure ν] (j : Fin m)
    (t ρ : ℝ) (b : X×X→X) (e : Tape X 0≃Tape X 0)
    (f : S→ℝ) (Γ : Measure S) :
    let r : Slots m 0 := .root j
    let hr : r.rows.Nodup := List.nodup_singleton _
    let c := fitted r hr e
    let g := imagePDF c f
    Γ.map c=densityLaw (vol d m) g → Measurable g →
      ((Γ.map c).map (shear j t)=densityLaw (vol d m) (g ∘ unshear j t)) ∧
      ∀y,Real.log (g (unshear j t y))-Real.log (heat ν ρ y.1*stdDensity y.2) =
        observedLog ν (.root t b) ρ r hr e f (unshear j t y) := by
  intro r hr c g hΓ hg
  refine ⟨map_density hΓ hg j t,fun y=>?_⟩
  have h := reference ν j t ρ b (unshear j t y)
  have hy : (unshear j t y).1+t • readBlock j (unshear j t y).2=y.1 := by
    rw [unshear_apply];simp
  have hA : (unshear j t y).2=y.2 := rfl
  rw [hy,hA] at h
  unfold observedLog
  change Real.log (g (unshear j t y))-Real.log (heat ν ρ y.1*stdDensity y.2)=_
  rw [h]
end
end ColdStartV13.VisitStackAuxiliaryRootShearDensity
#print axioms ColdStartV13.VisitStackAuxiliaryRootShearDensity.actual
