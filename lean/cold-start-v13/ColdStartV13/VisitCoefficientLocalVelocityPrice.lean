import ColdStartV13.VisitCoefficientLocalZeroVelocity
namespace ColdStartV13.VisitCoefficientLocalVelocityPrice
open Set Finset MeasureTheory ProbabilityTheory Real
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGrid ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.ClockScheduledPathRenderer ColdStartV13.ComparisonTableTree
open ColdStartV13.VisitCoefficientZeroSkewOrbit ColdStartV13.VisitCoefficientLocalZeroVelocity
open ColdStartV13.VisitCoefficientLocalZeroFibre ColdStartV13.VisitCoefficientLocalBarePoint
open ColdStartV13.VisitShift ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open ColdStartV13.GainSkewScalar ColdStartV13.VisitFreshFittedClock
open ColdStartV13.VisitFreshPhysicalVelocity ColdStartV13.ClockScheduledTableAddresses
open scoped ContDiff ENNReal
noncomputable section
variable {d : ℕ}
local notation "E" => Space d
local notation "Z" => E×E

def fibre (C : Data d) (u : C.ClockChoice) (i : Root C.p) (a : Prefix C.p C.H) (term : Bool) (x : E) :=
  ∫⁻ w,∫⁻ g,ENNReal.ofReal (∑k,(gaussianE C u i a term .vel x w g k)^2) ∂stdGaussian E ∂stdGaussian E

theorem actual (C : Data d) (u : C.ClockChoice) (i : Root C.p) (a : Prefix C.p C.H) (term : Bool) (x : E) :
    let hr:= radius_bounds C.frame.q_pos C.frame.q_ceil i.val (List.ofFn a.2)
    let r:=radius C.q i.val (List.ofFn a.2)
    let t:ℝ:=u i a
    let g:=endpoint (C.q^2)
    let Γ:=(stdGaussian E).prod (stdGaussian E)
    let v:=velocity C x hr.1 hr.2
    let J:=VisitFreshSignedPolynomial.poly d C.p C.q C.L
    ∃ S φ,(∀w,φ w=S (x,w) g) ∧ ODE C r g S ∧
     ∃ Ψ:ℝ→Z→Z,(∀z,Ψ 0 z=z) ∧ Γ.map (Ψ t)=Γ ∧
      (∀ z,HasDerivAt (fun s=>Ψ s z) (v (Ψ t z)) t) ∧
      let χ:=fun b=>VisitFreshSignedEndpoint.read φ b term
      let Φ:=fun b=>clock b term C.frame hr.1 hr.2 x
      let D:=fun b z=>Φ b t z-χ b (Ψ t z)
      let dD:=fun b z=>deriv (fun s=>Φ b s z) t-fderiv ℝ (χ b) (Ψ t z) (v (Ψ t z))
      let cost:=fun b=>(∫z,‖dD b z‖^2 ∂Γ)+2*sqrt (∫z,‖D b z‖^2 ∂Γ)*(J*sqrt (2*VisitFreshMomentPrices.price d 4))
      fibre C u i a term x≤ENNReal.ofReal (cost false+cost true) := by
  intro hr r t g Γ v J
  have hA:90≤C.A:=by have:=C.hA;omega
  obtain ⟨S,φ,hφ,hS,Ψ,h0,H⟩:=VisitFreshSignedEndpoint.actual hA C.k16 rfl C.cut C.hk hr.1 hr.2 C.hU C.hsc C.hlip C.x₀ C.hmode x
  obtain ⟨hM,hw⟩:=VisitCoefficientZeroSkewOrbit.read C hr.1 hr.2 x S hS φ hφ
  let μ:=gibbs (scaledPotential C.U C.a)
  let M:=fun w=>-((fderiv ℝ φ.symm (φ w)).comp (fderiv ℝ (fun c=>S (c,w) g) x))
  let Q:=fun w=>axisForce μ (scaledPotential C.U C.a) r x g (φ w)
  let v₀:=fun y:Z=>(1/2:ℝ) • (M y.1 y.2,meanForce μ (scaledPotential C.U C.a) r x-Q y.1)
  have hV : v=v₀ := by
    funext y
    simp [v,v₀,M,Q,velocity,driftV,hM,hw,r,g,μ,ContinuousLinearMap.comp_apply]
  obtain ⟨hm,hd,h⟩:=H t (u i a).property
  have hder z:HasDerivAt (fun s=>Ψ s z) (v (Ψ t z)) t := by rw [hV];exact hd z
  refine ⟨S,φ,hφ,hS,Ψ,h0,hm,hder,?_⟩
  intro χ Φ D dD cost
  let ZΔ := fun b=>Δ C u i a term b x
  have hh (b : Bool) : MemLp (ZΔ b) 2 Γ ∧ (∫z,‖ZΔ b z‖^2 ∂Γ)≤cost b := by
    change MemLp (fun z=>deriv (fun s=>Φ b s z) t - fderiv ℝ (Φ b t) z (v z)) 2 Γ ∧
      (∫ z,‖deriv (fun s=>Φ b s z) t-fderiv ℝ (Φ b t) z (v z)‖^2 ∂Γ)≤
      (∫ z,‖deriv (fun s=>Φ b s z) t-fderiv ℝ (χ b) (Ψ t z) (v (Ψ t z))‖^2 ∂Γ)+
        2*sqrt (∫ z,‖D b z‖^2 ∂Γ)*(J*sqrt (2*VisitFreshMomentPrices.price d 4))
    rw [hV]
    exact ⟨(h b term).2.2.2.1,(h b term).2.2.2.2.2⟩
  have hi (b:Bool) : Integrable (fun z=>‖ZΔ b z‖^2) Γ :=
    (memLp_two_iff_integrable_sq_norm (hh b).1.aestronglyMeasurable).mp (hh b).1
  let G:=fun z:Z=>‖ZΔ false z‖^2+‖ZΔ true z‖^2
  have hiG:Integrable G Γ:=(hi false).add (hi true)
  have hc: (∫z,G z ∂Γ)≤cost false+cost true := by
    rw [show (∫ z,G z ∂Γ)=(∫ z,‖ZΔ false z‖^2 ∂Γ)+∫ z,‖ZΔ true z‖^2 ∂Γ from integral_add (hi _) (hi _)]
    exact add_le_add (hh false).2 (hh true).2
  unfold fibre
  have hE (w g:E):(∑ k,(gaussianE C u i a term .vel x w g k)^2)=G (w,g) := energy C u i a term x (w,g)
  simp_rw [hE]
  rw [←lintegral_prod (fun z:Z=>ENNReal.ofReal (G z)) hiG.aestronglyMeasurable.aemeasurable.ennreal_ofReal,
    ←ofReal_integral_eq_lintegral_ofReal hiG (ae_of_all _ (fun _=>add_nonneg (sq_nonneg _) (sq_nonneg _)))]
  exact ENNReal.ofReal_le_ofReal hc
end
end ColdStartV13.VisitCoefficientLocalVelocityPrice
#print axioms ColdStartV13.VisitCoefficientLocalVelocityPrice.actual

