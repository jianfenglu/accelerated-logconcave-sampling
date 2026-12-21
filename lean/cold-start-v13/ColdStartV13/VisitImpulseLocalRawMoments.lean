import ColdStartV13.VisitCoefficientVelocityMoment
import ColdStartV13.VisitCoefficientFreshRefresh

/-! Qualitative full-tape second moments from the original conditional
Gaussian KL. The actual array is the same projected source, and its
score is read from that array, not from an independent active block. -/
namespace ColdStartV13.VisitImpulseLocalRawMoments
open MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.VisitRankOneGaussian ColdStartV13.VisitCoefficientReadJets
open ColdStartV13.VisitCoefficientSourceBochner ColdStartV13.VisitCoefficientVelocityMoment
open ColdStartV13.RetainedWarmLikelihood
open scoped ENNReal
noncomputable section
variable {m d:ℕ}
local notation "E"=>Space d
local notation "A"=>ArraySpace m d

theorem source_map (μ:Measure E) [IsProbabilityMeasure μ] (β:ℝ) (e:Fin m→ℝ) :
    (sourceRetainedJoint μ (axis β e) β).fst=
      ((retainedLaw μ β).prod (stdGaussian A)).map
        (fun a:E×A=>replaceProjection (axis β e) a.1 a.2) := by
  let J:=axis (d:=d) β e
  let f:=fun a:E×A=>replaceProjection J a.1 a.2
  let o:=fun a:E×E=>β • a.1+Real.sqrt (1-β^2) • a.2
  let γ:=stdGaussian E
  let Γ:=stdGaussian A
  have hf:Measurable f:=by unfold f replaceProjection;fun_prop
  have ho:Measurable o:=by unfold o;fun_prop
  change (sourceRetainedJoint μ J β).fst=((retainedLaw μ β).prod Γ).map f
  unfold sourceRetainedJoint Measure.fst retainedLaw
  rw [Measure.map_map measurable_fst (by unfold replaceProjection;fun_prop)]
  have hprod:=Measure.map_prod_map (μ.prod γ) Γ ho measurable_id
  rw [Measure.map_id] at hprod
  rw [hprod,Measure.map_map hf (ho.prodMap measurable_id)]
  rfl

theorem retained_probability (μ:Measure E) [IsProbabilityMeasure μ] (β:ℝ) :
    IsProbabilityMeasure (retainedLaw μ β) := by
  let o:=fun v:E×E=>β • v.1+Real.sqrt (1-β^2) • v.2
  have ho:Measurable o:=(measurable_fst.const_smul β).add
    (measurable_snd.const_smul (Real.sqrt (1-β^2)))
  exact (Measure.isProbabilityMeasure_map_iff ho.aemeasurable).mpr inferInstance

theorem probability (μ:Measure E) [IsProbabilityMeasure μ] (β:ℝ) (e:Fin m→ℝ) :
    IsProbabilityMeasure (sourceRetainedJoint μ (axis β e) β).fst := by
  let : IsProbabilityMeasure (retainedLaw μ β) := retained_probability μ β
  rw [source_map μ β e]
  have hf:Measurable (fun a:E×A=>replaceProjection (axis β e) a.1 a.2) := by
    unfold replaceProjection
    fun_prop
  exact (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance

theorem array_second (μ:Measure E) [IsProbabilityMeasure μ] (β:ℝ) (e:Fin m→ℝ)
    (hKL:klDiv μ (stdGaussian E)≠⊤) :
    MemLp (id:A→A) 2 (sourceRetainedJoint μ (axis β e) β).fst := by
  let J:=axis (d:=d) β e
  let ρ:=retainedLaw μ β
  let : IsProbabilityMeasure ρ := retained_probability μ β
  let Γ:=stdGaussian A
  let f:=fun a:E×A=>replaceProjection J a.1 a.2
  have hf:Measurable f:=by unfold f replaceProjection;fun_prop
  have h₀:MemLp (Prod.fst:E×A→E) 2 (ρ.prod Γ):=(retained_second (β:=β) μ hKL).comp_fst Γ
  have h₁:MemLp (Prod.snd:E×A→A) 2 (ρ.prod Γ):=(IsGaussian.memLp_id Γ 2 (by norm_num)).comp_snd ρ
  rw [source_map μ β e]
  change MemLp id 2 ((ρ.prod Γ).map f)
  apply (memLp_map_measure_iff (g:=id) measurable_id.aestronglyMeasurable hf.aemeasurable).mpr
  have h₂:MemLp (fun q:E×A=>q.1-J.adjoint q.2) 2 (ρ.prod Γ):=
    h₀.sub (J.adjoint.comp_memLp' h₁)
  exact h₁.add (J.comp_memLp' h₂)

theorem score_second (μ:Measure E) [IsProbabilityMeasure μ] {β:ℝ} (hb:0<β) (hβ:β^2<1)
    (e:Fin m→ℝ) (he:(∑k,e k^2)=β^2) (hKL:klDiv μ (stdGaussian E)≠⊤) :
    MemLp (fun y:A=>z μ β (normalizedRead β e y)) 2
      (sourceRetainedJoint μ (axis β e) β).fst := by
  let law:=(sourceRetainedJoint μ (axis β e) β).fst
  let R:=normalizedRead (d:=d) β e
  have hpush:law.map R=retainedLaw μ β:=read_law μ hb e he
  have hh:MemLp (z μ β) 2 (law.map R):=hpush ▸ score_l2 μ hβ hKL
  exact hh.comp_of_map R.continuous.aemeasurable

end
end ColdStartV13.VisitImpulseLocalRawMoments
#print axioms ColdStartV13.VisitImpulseLocalRawMoments.probability
#print axioms ColdStartV13.VisitImpulseLocalRawMoments.array_second
#print axioms ColdStartV13.VisitImpulseLocalRawMoments.score_second
