import ColdStartV13.VisitCoefficientZeroSkewOrbit
import ColdStartV13.VisitFreshPhysicalSkewCaps

namespace ColdStartV13.VisitCoefficientNativeThetaOrbit
open Set MeasureTheory ProbabilityTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitShift
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing ColdStartV13.GainSkewScalar
open ColdStartV13.VisitCoefficientConcreteMatrices ColdStartV13.VisitCoefficientZeroSkewOrbit
open ColdStartV13.VisitFreshPhysicalSkewCaps
open scoped ContDiff
noncomputable section
variable {d:ℕ}
local notation "E" => V (Fin d)
local notation "Z" => E×E
local notation "Γ" => Measure.prod (stdGaussian E) (stdGaussian E)

/-- The physical native half-clock (not an assumed comparison orbit),
with the exact original field and growth prices from the skew chart. -/
theorem actual (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1) (x:E):
    let s:=endpoint (C.q^2)
    let v:=velocity C x hr hr1
    ContDiff ℝ 1 v ∧
    (∀ z,‖v z‖≤fieldPrice d C.a r s (1/2)*(1+‖z‖)) ∧
    (∀ z,‖fderiv ℝ v z‖≤derivPrice d C.a r s (1/2)*(1+‖z‖)) ∧
    ∃Ψ:ℝ→Z→Z,(∀z,Ψ 0 z=z) ∧
      ContinuousOn (fun p:ℝ×Z=>Ψ p.1 p.2) (Icc (0:ℝ) 1 ×ˢ univ) ∧
      ∀ t∈Icc (0:ℝ) 1,Measure.map (Ψ t) Γ=Γ ∧ ContDiff ℝ 1 (Ψ t) ∧
        ∀z,HasDerivAt (fun u=>Ψ u z) (v (Ψ t z)) t ∧
          fderiv ℝ (Ψ t) z (v z)=v (Ψ t z):=by
  intro s v
  have hG:=gain_range C
  have hs:0<s:=lt_of_lt_of_le (by norm_num:(0:ℝ)<1/2) hG.1
  have hA:90≤C.A:=by have:=C.hA;omega
  have hq:0<C.q:=C.frame.q_pos
  have hq2:C.q≤1/2:=(ComparisonTableBounds.scheduled_row_inputs hA C.k16 rfl C.cut).2.2.1
  have ha8:C.a≤1/8:=by
    change C.q^C.A≤1/8
    calc _≤C.q^3:=pow_le_pow_of_le_one hq.le (hq2.trans (by norm_num)) (by omega)
         _≤((1/2):ℝ)^3:=pow_le_pow_left₀ hq.le hq2 _
         _=_:=by norm_num
  have hSmall:C.a*(r*s)^2≤1/8:=
    (mul_le_of_le_one_right C.pars.1.le (pow_le_one₀ (mul_nonneg hr.le hs.le)
      ((mul_le_of_le_one_right hr.le hG.2.le).trans hr1))).trans ha8
  obtain ⟨S,φ,hφ,hS,H⟩:=VisitFreshPhysicalSkewCaps.actual C.hk C.pars.1 hr hr1
    (by norm_num:(0:ℝ)<1/2) C.hU C.hsc C.hlip C.x₀ C.hmode hs hG.2 hSmall x
  obtain ⟨hM,he⟩:=read C hr hr1 x S hS φ hφ
  let μ:=gibbs (scaledPotential C.U C.a)
  let M:=fun w=>-((fderiv ℝ φ.symm (φ w)).comp (fderiv ℝ (fun w'=>S (w',w) s) x))
  let Q:=fun w=>axisForce μ (scaledPotential C.U C.a) r x s (φ w)
  let V₀:=fun p:Z=>(1/2:ℝ) • (M p.1 p.2,meanForce μ (scaledPotential C.U C.a) r x-Q p.1)
  have eq:v=V₀:=by
    funext z
    simp [v,V₀,M,Q,velocity,driftV,hM,he,s,μ,ContinuousLinearMap.comp_apply]
  rw [eq]
  exact H.2
end
end ColdStartV13.VisitCoefficientNativeThetaOrbit
#print axioms ColdStartV13.VisitCoefficientNativeThetaOrbit.actual
