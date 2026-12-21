import ColdStartV13.VisitMeanForceActivePrecision
import ColdStartV13.VisitMeanForceSourceWeak
import ColdStartV13.VisitCoefficientActiveBudget

namespace ColdStartV13.VisitMeanForceUnitActiveLaw
open Set MeasureTheory ProbabilityTheory Finset
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitRankOneGaussian
open ColdStartV13.VisitSpareAttenuation ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.VisitCoefficientSplitArray ColdStartV13.VisitCoefficientSourceBochner
open ColdStartV13.VisitCoefficientPhysicalPath ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.VisitCoefficientJointHessianPrice (gain)
open ColdStartV13.VisitMeanForceSourceWeak (rawLaw)
open scoped ENNReal
noncomputable section

private theorem map_prod_of_section {A B Z : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace Z] (μ : Measure A) (ν : Measure B) [SFinite ν]
    (f g : A×B→Z) (hf : Measurable f) (hg : Measurable g)
    (h : ∀a,ν.map (fun b=>f (a,b))=ν.map (fun b=>g (a,b))) :
    (μ.prod ν).map f=(μ.prod ν).map g := by
  ext s hs
  rw [Measure.map_apply hf hs,Measure.map_apply hg hs,Measure.prod_apply (hf hs),
    Measure.prod_apply (hg hs)]
  apply lintegral_congr
  intro a
  have hF : Measurable (fun b:B=>f (a,b)) :=
    hf.comp (measurable_const.prodMk measurable_id : Measurable (fun b:B=>(a,b)))
  have hG : Measurable (fun b:B=>g (a,b)) :=
    hg.comp (measurable_const.prodMk measurable_id : Measurable (fun b:B=>(a,b)))
  change ν ((fun b:B=>f (a,b)) ⁻¹' s)=ν ((fun b:B=>g (a,b)) ⁻¹' s)
  exact (Measure.map_apply (μ:=ν) hF hs).symm.trans
    ((congrArg (fun M : Measure Z=>M s) (h a)).trans (Measure.map_apply (μ:=ν) hG hs))

variable {d m : ℕ}
local notation "X" => Space d
local notation "Y" => ArraySpace (m+1) d
local notation "Z" => ArraySpace m d

def unitActive (μ : Measure X) (η : Fin m→ℝ) : Measure Z :=
  (μ.prod (stdGaussian Y)).map
    (fun z=>keep (replaceProjection (axis 1 (full 1 η)) z.1 z.2))

/-- The exact original active raw coordinates of the conditionally
refreshed tape, including untouched W and all physical rows, have
the same law as the literal β=1 source. No p-law is substituted. -/
theorem actual (μ : Measure X) [IsProbabilityMeasure μ] (η : Fin m→ℝ)
    (hη : mass η<1) {β : ℝ} (hβ : 0<β) (hηβ : mass η≤β^2) (hβ₁ : β^2≤1) :
    (rawLaw μ β (full β η)).map keep=unitActive μ η := by
  let Γ := stdGaussian Y
  let γ := stdGaussian X
  let J := axis (d:=d) 1 (full 1 η)
  let Q := axis (d:=d) β (full β η)
  let σ := Real.sqrt (1-β^2)
  let F := fun z : X×(Y×X)=>keep (canonicalGainSample Q β σ z.1 z.2)
  let G := fun z : X×(Y×X)=>keep (replaceProjection J z.1 z.2.1)
  let E := fun z : ((X×X)×Y)=>(replaceProjection Q (β • z.1.1+σ • z.1.2) z.2,z.1.1)
  let U := Prod.map (id : X→X) (Prod.swap : X×Y→Y×X)
  let V := (MeasurableEquiv.prodAssoc : ((X×X)×Y) ≃ᵐ (X×(X×Y)))
  let W := Prod.map (id : X→X) (Prod.fst : Y×X→Y)
  have hF : Measurable F := by unfold F canonicalGainSample; fun_prop
  have hG : Measurable G := by unfold G replaceProjection; fun_prop
  have hE : Measurable E := by unfold E replaceProjection; fun_prop
  have hU : Measurable U := measurable_id.prodMap measurable_swap
  have hW : Measurable W := measurable_id.prodMap measurable_fst
  have hk : Measurable (keep : Y→Z) := keep.continuous.measurable
  have hT : ((μ.prod γ).prod Γ).map (U ∘ V)=μ.prod (Γ.prod γ) := by
    rw [←Measure.map_map hU V.measurable,(measurePreserving_prodAssoc μ γ Γ).map_eq]
    unfold U
    rw [←Measure.map_prod_map _ _ measurable_id measurable_swap,Measure.map_id,Measure.prod_swap]
  have hFG : (μ.prod (Γ.prod γ)).map F=(μ.prod (Γ.prod γ)).map G := by
    apply map_prod_of_section μ (Γ.prod γ) F G hF hG
    intro p
    have h := VisitMeanForceActivePrecision.conditional η hη hβ hηβ hβ₁ p
    change (Γ.prod γ).map (fun a=>F (p,a))=_
      at h
    rw [h]
    let g := fun z:Y=>keep (replaceProjection J p z)
    have hg : Measurable g := by unfold g replaceProjection; fun_prop
    change Γ.map g=(Γ.prod γ).map (g ∘ Prod.fst)
    rw [←Measure.map_map hg measurable_fst,measurePreserving_fst.map_eq]
  have hLeft : (rawLaw μ β (full β η)).map keep=(μ.prod (Γ.prod γ)).map F := by
    change ((((μ.prod γ).prod Γ).map E).map Prod.fst).map keep=_
    rw [Measure.map_map hk measurable_fst,Measure.map_map (hk.comp measurable_fst) hE,
      ←hT,Measure.map_map hF (hU.comp V.measurable)]
    congr 1
    funext z
    change keep (replaceProjection Q (β • z.1.1+σ • z.1.2) z.2)=
      keep (remainder Q z.2+Q (β • z.1.1+σ • z.1.2))
    rw [replaceProjection_split]
  have hRight : (μ.prod (Γ.prod γ)).map G=unitActive μ η := by
    let g := fun z : X×Y=>keep (replaceProjection J z.1 z.2)
    have hg : Measurable g := by unfold g replaceProjection; fun_prop
    change (μ.prod (Γ.prod γ)).map (g ∘ W)=(μ.prod Γ).map g
    rw [←Measure.map_map hg hW]
    unfold W
    rw [←Measure.map_prod_map _ _ measurable_id measurable_fst,Measure.map_id,measurePreserving_fst.map_eq]
  exact hLeft.trans (hFG.trans hRight)

/-- The same unit-source active marginal as the comparison impulse,
for every original finite precision and every original physical gain
and reduction column. -/
theorem physical {p H : ℕ} (hp : 1≤p) (ζ : Reduction p H) (μ : Measure X)
    [IsProbabilityMeasure μ] {s prec : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hprec : 10≤prec) :
    let β := gain prec
    let η := retained p H ζ s
    (rawLaw μ β (full β η)).map keep=unitActive μ η := by
  intro β η
  obtain ⟨hβ,hEq,hβ₁⟩ := VisitCoefficientActiveBudget.physical_gain hprec
  have hη : mass η≤1/128 := (retained_mass hp ζ s).trans
    (by nlinarith [sq_nonneg ((1:ℝ)/16-s),mul_nonneg hs.1 (sub_nonneg.mpr hs.2)])
  have hLow : (1:ℝ)/2≤β^2 := by
    change 1/2≤(gain prec)^2
    rw [hEq]
    exact (le_div_iff₀ (by linarith : 0<1+prec)).mpr (by linarith)
  exact actual μ η (by linarith) hβ (by linarith) hβ₁.le

#print axioms actual
#print axioms physical
end
end ColdStartV13.VisitMeanForceUnitActiveLaw
