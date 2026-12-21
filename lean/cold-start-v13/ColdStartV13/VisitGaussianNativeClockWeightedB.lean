import ColdStartV13.VisitGaussianClockWeightedBC
import ColdStartV13.VisitGaussianJointPhysicalClock
import ColdStartV13.VisitGaussianClockIdent
import ColdStartV13.V13SignedAngularSpatialAnalytic

open Set MeasureTheory
open scoped ContDiff Topology
open ColdStartV13.GaussianSobolev ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open ColdStartV13.RegSpaceForceIdentity ColdStartV13.ImplicitRowVolterra
open ColdStartV13.GainSkewScalar ColdStartV13.GainAngleRead ColdStartV13.SignedAngularSource ColdStartV13.V13OrderedGainGeometry
open ColdStartV13.ImplicitRowBlockLift ColdStartV13.VisitGaussianFixedCenter
open ColdStartV13.VisitGaussianClockPowers ColdStartV13.VisitGaussianClockLie
open ColdStartV13.VisitGaussianClockIdent ColdStartV13.VisitGaussianClockPairLaw
open ColdStartV13.VisitGaussianClockKernel ColdStartV13.VisitGaussianClockData
open ColdStartV13.ClockMatrixInverse ColdStartV13.VisitGaussianAdmissible ColdStartV13.VisitGaussianNoiseCut
open ColdStartV13.SignedAngularSpatialAnalytic ColdStartV13.SignedAngularProductDiv
namespace ColdStartV13.VisitGaussianNativeClockWeightedB
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E"=>V ι
local notation "W"=>V (Bool×ι)
local notation "X"=>V (Option Bool×ι)
local notation "P"=>E×W
local notation "Path"=>C(UnitInterval,E)
local notation "I"=>Icc (0:ℝ) 1

set_option maxRecDepth 2900 in
set_option maxHeartbeats 1500000 in
/-- Physical weighted clock update on one selected original orbit,
quantified before the time, signal and every original path prefix. -/
theorem actual {U:E→ℝ} {κ a r c t θ δ:ℝ}
    (hk:1≤κ) (ha:0<a) (hr:0<r) (hr1:r≤1) (hU:ContDiff ℝ 1 U)
    (hsc:StrongConvexOn univ κ⁻¹ U)
    (hLip:∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀:E) (hmode:∀x,U x₀≤U x) (hc:0<c) (hc1:c<1) (hSmall:a*(r*c)^2≤1/8)
    (x:E) (ha1:a≤1) (grade:|δ| * a * r≤(Real.sqrt (1-c^2)/2)^2)
    (hsmall:a*3≤1/8) (hd:t^2+θ^2<1)
    (Y Q:X→Path) (hY:∀p,Y p=affine r t θ p+orderedOp r t θ (Q p))
    (hQ:∀p s,Q p s=posteriorForce (scaledPotential U a) (width r t θ s) (Y p s)):
    let F:=scaledPotential U a
    let ρ:=Real.sqrt (1-c^2)/2
    ∃ S:(E×E)→ℝ→E,∃ φ:E≃E,
      (∀w,φ w=S (x,w) c) ∧
      (∀p,S p 0=p.2 ∧ ∀v∈Icc 0 c,HasDerivWithinAt (S p)
        (-r • axisForce (gibbs F) F r p.1 v (S p v)) (Icc 0 c) v) ∧
      ∃ Ψ:ℝ→W→W, (∀w,Ψ 0 w=w) ∧
        (∀u∈I,MeasurePreserving (Ψ u) (gaussian (Bool×ι)) (gaussian (Bool×ι))) ∧
        let K:=restricted (VisitGaussianPhysicalInverse.entries (clockMatrix S x c δ φ)) x twoCoordinates twoCoordinates
        ∀u∈I,∀s:UnitInterval,∀p:P,
          let q:=fun u (p:P)=>Q (includeBlock none p.1+twoBlocks (Ψ u p.2)) s
          let f:=fun (x:E) (j:ι) (w:W)=>Q (includeBlock none x+twoBlocks w) s j
          let out:=fun (p:P)=>WithLp.toLp 2 (fun j:ι=>flux ρ K (grad ρ (f p.1 j)) (Ψ u p.2))
          HasDerivWithinAt (fun t=>fderiv ℝ (q t) p) (fderiv ℝ out p) I u:=by
  intro F ρ
  obtain ⟨S,φ,hφ,hS,_,hV,hstat,Ψ,hΨ₀,hΨJ,hΨ⟩:=
    VisitGaussianJointPhysicalClock.physical_orbit hk ha hr hr1 hU hsc hLip x₀ hmode hc hc1 x δ
  let bfield:=fun w:E=>meanForce (gibbs F) F r x-axisForce (gibbs F) F r x c (φ w)
  let M:=fun w=>-((fderiv ℝ φ.symm (φ w)).comp (fderiv ℝ (fun y=>S (y,w) c) x))
  let V:=fun p:E×E=>δ • (M p.1 p.2,bfield p.1)
  let Vp:=fun w:W=>join (V (cut w))
  let PΨ:=fun u (w:W)=>join (Ψ u (cut w))
  let K:=restricted (VisitGaussianPhysicalInverse.entries (clockMatrix S x c δ φ)) x twoCoordinates twoCoordinates
  have hS':
      ∀p,S p 0=p.2 ∧ ∀v∈Icc 0 c,HasDerivWithinAt (S p)
        (-r • meanForce (gibbs F) F (r*Real.sqrt (1-v^2)) (p.1+(r*v) • S p v))
        (Icc 0 c) v:=hS
  have hK:∀i j,Good (K i j):=
    (noise_K hk ha hr hr1 hU hsc hLip x₀ hmode hc hc1 hSmall S hS' x φ hφ 0 δ ha1 grade 1
      zero_lt_one (by norm_num)).1
  have hsq:0<1-c^2:=by nlinarith only [mul_pos (sub_pos.mpr hc1) (show 0<1+c by linarith)]
  have hρ:0<ρ:=by dsimp [ρ]; positivity
  have HK: (∀i j (w:W),K i j w= -K j i w) ∧ (∀w:W,vel ρ K w=Vp w):=
    selected_velocity S x c δ φ bfield hρ hV hstat
  have hp(u:ℝ)(hu:u∈I):MeasurePreserving (Ψ u) (γ₂ ι) (γ₂ ι):=
    ⟨(hΨ u hu).2.1.continuous.measurable,(hΨ u hu).1⟩
  have hdΨ(u:ℝ)(hu:u∈I)(w:E×E):HasDerivAt (fun y=>Ψ y w) (V (Ψ u w)) u:=
    ((hΨ u hu).2.2 w).1
  have HP:=conjugate ρ K V HK.2 Ψ hp hdΨ
  let J:=Ioo (-1:ℝ) 2
  have hIJ:I⊆J:=fun t ht=>⟨by linarith [ht.1],by linarith [ht.2]⟩
  let P₀:=fun p:ℝ×W=>(p.1,cut p.2)
  have hP₀:ContDiff ℝ 1 P₀:=contDiff_fst.prodMk ((cut (ι:=ι)).contDiff.comp contDiff_snd)
  have hP:ContDiffOn ℝ 1 (fun p:ℝ×W=>PΨ p.1 p.2) (J ×ˢ univ):=
    (join (ι:=ι)).contDiff.comp_contDiffOn (hΨJ.comp hP₀.contDiffOn (fun p hp=>⟨hp.1,mem_univ _⟩))
  have hVp:ContDiff ℝ 1 Vp:=(join (ι:=ι)).contDiff.comp (hV.comp (cut (ι:=ι)).contDiff)
  have hP₀':∀w,PΨ 0 w=w:=by intro w;simp only [PΨ,hΨ₀,join_cut]
  have hPP(v:ℝ)(hv:v∈I):MeasurePreserving (PΨ v) (gaussian (Bool×ι)) (gaussian (Bool×ι)):=
    HP.2 v hv
  have hFlow(v:ℝ)(hv:v∈I)(w:W):
      HasDerivWithinAt (fun t=>PΨ t w) (Vp (PΨ v w)) I v:=by
    rw [←HK.2 (PΨ v w)]
    exact HP.1 v hv w
  refine ⟨S,φ,hφ,hS,PΨ,hP₀',hPP,?_⟩
  intro K' u hu s p
  let f:=fun p:X=>Q p s
  let ev:Path→L[ℝ]E:=ContinuousMap.evalCLM ℝ s
  have hQreg:ContDiff ℝ ∞ Q:=
    (actual_force_spatial_analytic hk ha hr hr1 hsmall hU hsc hLip x₀ hmode hd Y Q hY hQ).of_le (by simp)
  have hf:ContDiff ℝ ∞ f:=ev.contDiff.comp hQreg
  change HasDerivWithinAt
    (fun t=>fderiv ℝ (fun p:P=>f (includeBlock none p.1+twoBlocks (PΨ t p.2))) p)
    (fderiv ℝ (fun p:P=>WithLp.toLp 2 (fun j:ι=>flux ρ K
      (grad ρ (fun w:W=>f (includeBlock none p.1+twoBlocks w) j)) (PΨ u p.2))) p) I u
  exact VisitGaussianClockWeightedBC.vector_B K hK HK.1 Vp hVp (fun w=>(HK.2 w).symm)
    f hf PΨ hP₀' J isOpen_Ioo hIJ hP hFlow u hu p
end
end ColdStartV13.VisitGaussianNativeClockWeightedB
#print axioms ColdStartV13.VisitGaussianNativeClockWeightedB.actual
