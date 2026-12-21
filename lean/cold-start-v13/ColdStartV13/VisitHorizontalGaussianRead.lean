import ColdStartV13.VisitLocalHorizontalPrice
import ColdStartV13.VisitFreshScalarLaw
namespace ColdStartV13.VisitHorizontalGaussianRead
open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.GaussianSobolev ColdStartV13.GaussianObservation ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing ColdStartV13.CurvatureBridge
open ColdStartV13.VisitLocalHorizontalJets ColdStartV13.VisitLocalHorizontalPrice ColdStartV13.GainSkewScalar
open scoped ContDiff Topology NNReal
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E"=>V ι

omit [DecidableEq ι] in
/-- A fixed nonzero vertical gain leaves an exactly scalar horizontal
law after scaling, including any finite endpoint t and the actual
same Gaussian seed. No fresh resampling of the ordered read. -/
theorem law {U:E→ℝ} {κ:ℝ} {a:ℝ≥0}
    (hk:1≤κ) (ha:0<a) (hU:ContDiff ℝ 1 U) (hsc:StrongConvexOn univ κ⁻¹ U)
    (hLip:∀ p q,‖fderiv ℝ U p-fderiv ℝ U q‖≤‖p-q‖)
    (x₀:E) (hmode:∀ x,U x₀≤U x) {r h θ b:ℝ} (hr:0<r) (hr1:r≤1) (hh:0<h) (hh1:h≤1)
    (hθ:h^2+θ^2=1) (hb:0<b) (hbh:b<h) (Q:E×E→ℝ→E)
    (hQ:∀ p,Q p 0=p.2 ∧ ∀ t∈Icc 0 b,HasDerivWithinAt (Q p)
      ((-r) • horizontal (meanForce (gibbs (scaledPotential U a)) (scaledPotential U a)) p.1 r θ (t,Q p t)) (Icc 0 b) t)
    (X:E) (t:ℝ) (ht:t∈Icc 0 b):
    let F:=scaledPotential U a
    Measurable (fun z=>Q (X,z) t) ∧ (stdGaussian E).map (fun z=>Q (X,z) t)=
      (linearObservationJoint (gibbs F) X (r*h) (t/h) (Real.sqrt (1-(t/h)^2))).fst:=by
  intro F
  let f:=meanForce (gibbs F) F
  let fT:=fun s:ℝ=>h*s
  let S:=fun (p:E×E) (s:ℝ)=>Q p (h*s)
  have hmap:MapsTo fT (Icc 0 (b/h)) (Icc 0 b):=by
    intro v hv
    exact ⟨mul_nonneg hh.le hv.1,(mul_le_mul_of_nonneg_left hv.2 hh.le).trans_eq (mul_div_cancel₀ b hh.ne')⟩
  have hb':0<b/h:=div_pos hb hh
  have hbh':b/h<1:=(div_lt_one hh).2 hbh
  have hS (p:E×E):S p 0=p.2 ∧ ∀ s∈Icc 0 (b/h),HasDerivWithinAt (S p)
    (-(r*h) • axisForce (gibbs F) F (r*h) p.1 s (S p s)) (Icc 0 (b/h)) s:=by
    refine ⟨by simpa [S] using (hQ p).1,?_⟩
    intro s hs
    have lh:HasDerivAt fT h s:=by simpa [fT] using (hasDerivAt_id s).const_mul h
    have H:=((hQ p).2 (h*s) (hmap hs)).scomp s lh.hasDerivWithinAt hmap
    change HasDerivWithinAt (S p) (h • ((-r) • horizontal f p.1 r θ (h*s,Q p (h*s)))) (Icc 0 (b/h)) s at H
    have hscale:(h*s)/h=s:=mul_div_cancel_left₀ s hh.ne'
    have hw:r*Real.sqrt (1-(h*s)^2-θ^2)=r*h*Real.sqrt (1-s^2):=by rw [←width_change hh hθ,hscale,mul_assoc]
    have hx:r*(h*s)=r*h*s:=by ring
    have hfield:horizontal f p.1 r θ (h*s,Q p (h*s))=axisForce (gibbs F) F (r*h) p.1 s (S p s):=by
      unfold horizontal axisForce
      change f _ _=f _ _
      rw [hw,hx]
    rw [hfield,smul_smul,show h*(-r)=-(r*h) from by ring] at H;exact H
  have hg:t/h∈Icc 0 (b/h):=⟨div_nonneg ht.1 hh.le,div_le_div_of_nonneg_right ht.2 hh.le⟩
  have H:=VisitFreshScalarLaw.any_axis hk (show 0<(a:ℝ) from ha) (mul_pos hr hh) (by nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hh1)])
    hU hsc hLip x₀ hmode hb' hbh' S hS X (t/h) hg
  simpa only [S,mul_div_cancel₀ t hh.ne'] using H

/-- The derivative price on the original Gaussian for any actual
horizontal path used in the local ordered read, uniformly in its
conditioned centre. hQ is just the ODE already supplied by the joint
angle family; no law or square-integrability premise is accepted. -/
theorem same_seed_price {U:E→ℝ} {κ:ℝ} {a:ℝ≥0}
    (hk:1≤κ) (ha:0<a) (hU:ContDiff ℝ 1 U) (hsc:StrongConvexOn univ κ⁻¹ U)
    (hLip:∀ p q,‖fderiv ℝ U p-fderiv ℝ U q‖≤‖p-q‖)
    (x₀:E) (hmode:∀ x,U x₀≤U x) {r h θ b:ℝ} (hr:0<r) (hr1:r≤1) (hh:0<h) (hh1:h≤1)
    (hθ:h^2+θ^2=1) (hb:0<b) (hbh:b<h) (Q:E×E→ℝ→E)
    (hQ:∀ p,Q p 0=p.2 ∧ ∀ t∈Icc 0 b,HasDerivWithinAt (Q p)
      ((-r) • horizontal (meanForce (gibbs (scaledPotential U a)) (scaledPotential U a)) p.1 r θ (t,Q p t)) (Icc 0 b) t)
    (X:E) (k:ι) (t:ℝ) (ht:t∈Icc 0 b) (hnt:t≠0):
    let F:=scaledPotential U a
    let f:=meanForce (gibbs F) F
    let ρ:=r*h
    let g:=t/h
    let s:=Real.sqrt (1-g^2)
    let J:=fun z:E=>hjet f X r θ 2 (t,Q (X,z) t) k
    MemLp J 2 (stdGaussian E) ∧ (∫ z,(J z)^2 ∂stdGaussian E)≤
      ((2/h)^2*ρ⁻¹)^2*rowCap ((a:ℝ)*ρ^2) g s := by
  intro F f ρ g s J
  obtain ⟨hM,hL⟩:=law hk ha hU hsc hLip x₀ hmode hr hr1 hh hh1 hθ hb hbh Q hQ X t ht
  have hgg:0≤g:=div_nonneg ht.1 hh.le
  have hgl:g<1:=(div_lt_one hh).2 (ht.2.trans_lt hbh)
  have hdom:g^2<1:=by nlinarith only [mul_nonneg hgg (sub_nonneg.mpr hgl.le),hgl]
  have H:=actual_local_row hk ha hU hsc hLip x₀ hmode X k hr hh hθ hdom hnt
  let S:=fun z:E=>hjet f X r θ 2 (t,z) k
  change MemLp S 2 (linearObservationJoint (gibbs F) X ρ g s).fst ∧ (∫ z,(S z)^2 ∂(linearObservationJoint (gibbs F) X ρ g s).fst)≤_ at H
  change (stdGaussian E).map (fun z=>Q (X,z) t)=(linearObservationJoint (gibbs F) X ρ g s).fst at hL
  rw [←hL] at H
  refine ⟨H.1.comp_of_map hM.aemeasurable,?_⟩
  exact (integral_map hM.aemeasurable (H.1.aestronglyMeasurable.pow 2)).symm.trans_le H.2

end
end ColdStartV13.VisitHorizontalGaussianRead
#print axioms ColdStartV13.VisitHorizontalGaussianRead.law
#print axioms ColdStartV13.VisitHorizontalGaussianRead.same_seed_price

