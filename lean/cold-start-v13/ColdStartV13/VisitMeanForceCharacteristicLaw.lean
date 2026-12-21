import ColdStartV13.VisitMeanForceMovingCompact
import ColdStartV13.GainBackward

/-! Identification of the true moving finite-p raw law by the compact
backward test.  This is law uniqueness for the actual weight path,
not an assumption that an arbitrary choice of curves carries the law. -/
namespace ColdStartV13.VisitMeanForceCharacteristicLaw
open Set Filter MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitCoefficientMaterialLaw
open ColdStartV13.VisitMeanForceSourceWeak ColdStartV13.GainBackward
open scoped Topology
noncomputable section
variable {m d:ℕ}
local notation "X"=>Space d
local notation "Y"=>ArraySpace m d

theorem actual (μ:Measure X) [IsProbabilityMeasure μ] {β:ℝ}
    (hb:0<β) (hβ:β^2<1) (e h:ℝ→Fin m→ℝ)
    (J I:Set ℝ) (hJ:IsCompact J) (hI:IsOpen I) (hIc:IsPreconnected I)
    (hN:∀t∈I,J∈𝓝 t)
    (he:∀s∈J,∀i,HasDerivAt (fun r=>e r i) (h s i) s)
    (hh:∀i,ContinuousOn (fun s=>h s i) J)
    (hm:∀s∈J,(∑i,e s i^2)=β^2)
    (F:ℝ→Y≃Y)
    (hF:ContDiffOn ℝ 1 (fun q:ℝ×Y=>F q.1 q.2) (I×ˢuniv))
    (hR:ContDiffOn ℝ 1 (fun q:ℝ×Y=>(F q.1).symm q.2) (I×ˢuniv))
    (hD:∀t∈I,∀y,HasDerivAt (fun s=>F s y) (velocity μ β (e t) (h t) (F t y)) t)
    {a b:ℝ} (ha:a∈I) (hbr:b∈I):
    let ρ:=fun s=>rawLaw μ β (e s)
    Measure.map (fun y=>F b ((F a).symm y)) (ρ a)=ρ b:=by
  intro ρ
  let Φ:=fun y=>F b ((F a).symm y)
  have hcOne (t:ℝ) (ht:t∈I) (Z:ℝ×Y→Y) (hZ:ContDiffOn ℝ 1 Z (I×ˢuniv)):
      ContDiff ℝ 1 (fun y=>Z (t,y)):=by
    apply contDiff_iff_contDiffAt.mpr
    intro y
    exact ((hZ (t,y) ⟨ht,trivial⟩).contDiffAt ((hI.prod isOpen_univ).mem_nhds
      ⟨ht,trivial⟩)).comp y (contDiff_const.prodMk contDiff_id).contDiffAt
  have hΦ:Continuous Φ:=
    (hcOne b hbr _ hF).continuous.comp (hcOne a ha _ hR).continuous
  let : IsProbabilityMeasure (ρ a):= VisitImpulseLocalRawMoments.probability μ β (e a)
  let : IsProbabilityMeasure (ρ b):= VisitImpulseLocalRawMoments.probability μ β (e b)
  let : IsProbabilityMeasure (Measure.map Φ (ρ a)):=
    (Measure.isProbabilityMeasure_map_iff hΦ.measurable.aemeasurable).2 inferInstance
  apply ColdStartV13.GainSmoothMeasureExt.probability_ext_smooth_compact
  intro ψ hψ hψc
  rw [integral_map hΦ.measurable.aemeasurable hψ.continuous.aestronglyMeasurable]
  let B:=fun s=>∫y,ψ (F b ((F s).symm y)) ∂ρ s
  have hBd (t:ℝ) (ht:t∈I):HasDerivAt B 0 t:=by
    obtain ⟨T,hT,hTc,hTe⟩:=compact_backward_test_local I hI F b t hbr ht hF hR ψ hψ hψc
    let v:=velocity μ β (e t) (h t)
    have hZero (y:Y):fderiv ℝ (fun z=>T (t,z)) y (v y)= -fderiv ℝ T (t,y) (1,0):=by
      let z:=(F t).symm y
      have hz:F t z=y:=(F t).apply_symm_apply y
      have hO:HasDerivAt (fun s=>(s,F s z)) ((1:ℝ),v y) t:=
        (hasDerivAt_id' t).prodMk (by simpa only [hz] using hD t ht z)
      have hTy:HasDerivAt (fun s=>T (s,F s z)) (fderiv ℝ T (t,y) (1,v y)) t:=by
        have hbase:HasFDerivAt T (fderiv ℝ T (t,y)) (t,F t z):=by
          rw [hz]
          exact (hT.differentiable one_ne_zero _).hasFDerivAt
        exact hbase.comp_hasDerivAt t hO
      have hT₀:HasDerivAt (fun s=>T (s,F s z)) 0 t:=by
        apply (hasDerivAt_const t (ψ (F b z))).congr_of_eventuallyEq
        filter_upwards [hTe] with s hs
        rw [hs (F s z),(F s).symm_apply_apply]
      have hSp:= (hT.differentiable one_ne_zero (t,y)).hasFDerivAt.comp y
        (hasFDerivAt_prodMk_right (𝕜:=ℝ) t y)
      rw [show fderiv ℝ (fun z=>T (t,z)) y=_ from hSp.fderiv]
      change fderiv ℝ T (t,y) (0,v y)=_
      have hhAdd:fderiv ℝ T (t,y) (1,0)+fderiv ℝ T (t,y) (0,v y)=0:=by
        rw [← map_add,show ((1:ℝ),(0:Y))+((0:ℝ),v y)=(1,v y) from by ext <;> simp]
        exact hTy.unique hT₀
      linarith
    have hActual:=VisitMeanForceMovingCompact.actual μ hb hβ e h (hN t ht) hJ he hh hm T hT hTc
    have hV0:((∫y,fderiv ℝ T (t,y) (1,0) ∂ρ t)+
      ∫y,fderiv ℝ (fun z=>T (t,z)) y (v y) ∂ρ t)=0:=by
      simp only [hZero,integral_neg,add_neg_cancel]
    apply (hActual.congr_deriv hV0).congr_of_eventuallyEq
    filter_upwards [hTe] with s hs
    exact integral_congr_ae (ae_of_all _ fun y=>(hs y).symm)
  have hConst:=hI.is_const_of_deriv_eq_zero hIc
    (fun t ht=>(hBd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht=>(hBd t ht).deriv) ha hbr
  simpa only [B,Φ,Equiv.apply_symm_apply] using hConst

end
end ColdStartV13.VisitMeanForceCharacteristicLaw
#print axioms ColdStartV13.VisitMeanForceCharacteristicLaw.actual
