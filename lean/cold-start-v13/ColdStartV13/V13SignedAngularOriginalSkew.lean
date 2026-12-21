import ColdStartV13.V13SignedAngularOriginalCorrection
import ColdStartV13.V13SignedAngularFlattenMaterial
import ColdStartV13.V13SignedAngularFlatLaw
open Set MeasureTheory InnerProductSpace
open scoped Topology
open ColdStartV13.GaussianSobolev ColdStartV13.GainPath ColdStartV13.GainCenterField
open ColdStartV13.ImplicitRowVolterra ColdStartV13.V13OrderedGainGeometry
open ColdStartV13.SignedAngularOrderedLift ColdStartV13.SignedAngularCenterColumn
open ColdStartV13.SignedAngularVelocityGaussian
open ColdStartV13.SignedAngularSource ColdStartV13.SignedAngularChart
open ColdStartV13.SignedAngularTangentBank ColdStartV13.SignedAngularMaterialLaw
open ColdStartV13.SignedAngularScheduleScale ColdStartV13.SignedAngularPairBochner
open ColdStartV13.SignedAngularCalibratedIntegral ColdStartV13.SignedAngularCalibration
open ColdStartV13.SignedAngularOriginalCorrection ColdStartV13.SignedAngularFlattenMaterial
open ColdStartV13.SignedAngularFlatLaw ColdStartV13.SignedAngularSkewNorm
open ColdStartV13.GibbsCurvature ColdStartV13.RegSpaceForceIdentity
namespace ColdStartV13.SignedAngularOriginalSkew
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E" => V ι
local notation "W" => E×E
local notation "D" => V (ι⊕ι)
local notation "X" => E×W
local notation "Path" => C(UnitInterval,E)
def pathK (F:E→ℝ) (r t θ ψ:ℝ) (Q:X→Path) (x:E) (d:Gain) (u:UnitInterval)
    (p:D) : D→L[ℝ]D:=
  let g:Gain:=(orderedGain t θ false u,orderedGain t θ true u)
  let O:=fun v:W=>observe r t θ Q u (x,v)
  let J:=(flatten ι).comp ((fderiv ℝ O (split ι p)).inverse.comp (unflatten ι))
  let H:=fderiv ℝ (posteriorForce F (r*radius g)) (liftedCenter r g (r • x,O (split ι p)))
  skewBank J H ((flatten ι).comp (gainBank (tangent ψ u))) ((flatten ι).comp (gainBank d))

set_option maxHeartbeats 650000 in
/-- On both true signed legs, the same original Gaussian correction
has derivative precisely the divergence of the pulled-back
canonical skew matrix. There is no angular-force derivative on the RHS. -/
theorem original_skew_ode {U:E→ℝ} {κ a r t ψ:ℝ}
    (hk:1≤κ) (ha:0<a) (hr:0<r) (hr1:r≤1)
    (hU:ContDiff ℝ 1 U) (hsc:StrongConvexOn univ κ⁻¹ U)
    (hLip:∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀:E) (hmode:∀x,U x₀≤U x)
    (Y Q:ℝ×X→Path)
    (hQc:∀p,t^2+(signedAngle ψ p.1)^2<1→ContDiffAt ℝ 2 Q p)
    (hY:∀z,t^2+(signedAngle ψ z)^2<1→∀q:X,
      Y (z,q)=affine r t (signedAngle ψ z) (packed q.1 q.2.1 q.2.2)+orderedOp r t (signedAngle ψ z) (Q (z,q)))
    (hQ:∀z,t^2+(signedAngle ψ z)^2<1→∀q:X,∀s,
      Q (z,q) s=posteriorForce (scaledPotential U a) (width r t (signedAngle ψ z) s) (Y (z,q) s))
    (z:ℝ) (hz:t^2+(signedAngle ψ z)^2<1) (x:E) (p:D) :
    let F:=scaledPotential U a
    let θ:=signedAngle ψ z
    let c:=projIcc (0:ℝ) 1 zero_le_one
    let w:=split ι p
    let q:=fun u=>extend (Q (z,(x,w))) u
    let O:=fun ξ w u=>obs r t (signedAngle ψ ξ) w.1 w.2 (Q (ξ,(x,w))) (c u)
    let J:=fun u=>(fderiv ℝ (fun w=>O z w u) w).inverse
    let A:=fun u=>deriv (fun ξ=>O ξ w u) z
    let h:=fun u=>tangent ψ (c u)
    let V:=fun u=>flatten ι (correction r J A (fun u=>gainBank (h u)) q u)
    let K:=fun d u=>pathK F r t θ ψ (fun x=>Q (z,x)) x d (c u)
    V 0=0 ∧
    (∀u∈Set.Icc (0:ℝ) (1/2),HasDerivWithinAt V
      (r^2 • skewD (K (0,2*θ) u) p) (Set.Icc 0 (1/2)) u) ∧
    (∀u∈Set.Icc (1/2:ℝ) 1,HasDerivWithinAt V
      (r^2 • skewD (K (2*t,0) u) p) (Set.Icc (1/2) 1) u) :=by
  intro F θ c w q O J A h V K
  have hS:ContDiff ℝ 2 (fun q:X=>Q (z,q)):=contDiff_iff_contDiffAt.mpr fun q=>
    (hQc (z,q) hz).comp q (contDiffAt_const.prodMk contDiffAt_id)
  let g:=fun u=>gainAt t ψ (c u) z
  let P:=fun p:Gain×W=>pairForce (gibbs F) F r (r • x) p.1 p.2
  let M:=fun d u=>fderiv ℝ P (g u,O z w u) (d,physicalDrift r d (q u))
  have he(d:Gain)(u:ℝ):r • flatten ι (J u (gainBank (h u) (M d u)-gainBank d (M (h u) u)))=
      r^2 • skewD (K d u) p:=by
    have hflat:=flat_material hk ha hr hr1 hz hU hsc hLip x₀ hmode
      (fun q=>Y (z,q)) (fun q=>Q (z,q)) hS (fun q=>hY z hz q) (fun q=>hQ z hz q) (c u) x
    dsimp only at hflat
    rcases hflat with ⟨hP,hJ,hH,hLeft,hRight,hSym,hPQ,hM⟩
    let O₁:=fun w=>O z w u
    let J₁:=fun (p:D)=>(flatten ι).comp ((fderiv ℝ O₁ (split ι p)).inverse.comp (unflatten ι))
    let H₁:=fun p:D=>fderiv ℝ (posteriorForce F (r*radius (g u))) (liftedCenter r (g u) (r • x,O₁ (split ι p)))
    let G:=fun h₁:Gain=>(flatten ι).comp (gainBank («E»:=E) h₁)
    let N:=fun (d₁:Gain) (p:D)=>fderiv ℝ P (g u,O₁ (split ι p))
      (d₁,physicalDrift r d₁ (P (g u,O₁ (split ι p))))
    have hd:=literal_cross (fun v=>flatten ι (O₁ (split ι v))) J₁ H₁ (G (h u)) (G d) hP
      (hJ.differentiable one_ne_zero) (hH.differentiable one_ne_zero) hLeft hRight hSym
      (N d) (N (h u)) r p (hM d p) (hM (h u) p)
    have hN(e:Gain):N e p=M e u:=by
      have hh:P (g u,O₁ (split ι p))=q u:=hPQ p
      unfold N M
      rw [hh]
    rw [hN,hN] at hd
    change _=r^2 • skewD (K d u) p at hd
    have he:(J₁ p) (G (h u) (M d u)-G d (M (h u) u))=
        flatten ι (J u (gainBank (h u) (M d u)-gainBank d (M (h u) u))):=by
      dsimp only [J₁,G,ContinuousLinearMap.comp_apply]
      rw [←map_sub]
      change (split ι).symm ((fderiv ℝ O₁ (split ι p)).inverse
        ((split ι) ((split ι).symm (gainBank (h u) (M d u)-gainBank d (M (h u) u)))))=_
      rw [(split ι).apply_symm_apply]
      rfl
    rwa [he] at hd
  have hV:=original_calibrated_ode hk ha hr hr1 hU hsc hLip x₀ hmode Y Q
    (fun p hp=>(hQc p hp).of_le (by norm_num)) hY hQ z hz x w
  refine ⟨?_,?_,?_⟩
  · change (flatten ι) (correction r J A (fun u=>gainBank (h u)) q 0)=0
    rw [show correction r J A (fun u=>gainBank (h u)) q 0=0 from
      original_correction_zero r t ψ z w (fun ξ=>Q (ξ,(x,w))) J,map_zero]
  · intro u hu
    have hh:HasDerivWithinAt (correction r J A (fun u=>gainBank (h u)) q)
        (r • J u (gainBank (h u) (M (0,2*θ) u)-gainBank (0,2*θ) (M (h u) u))) (Set.Icc 0 (1/2)) u:=
      hV.1 u hu
    have hf:=((flatten ι).hasFDerivAt).comp_hasDerivWithinAt u hh
    refine hf.congr_deriv ?_
    rw [map_smul,he]
  · intro u hu
    have hh:HasDerivWithinAt (correction r J A (fun u=>gainBank (h u)) q)
        (r • J u (gainBank (h u) (M (2*t,0) u)-gainBank (2*t,0) (M (h u) u))) (Set.Icc (1/2) 1) u:=
      hV.2 u hu
    have hf:=((flatten ι).hasFDerivAt).comp_hasDerivWithinAt u hh
    refine hf.congr_deriv ?_
    rw [map_smul,he]
end
end ColdStartV13.SignedAngularOriginalSkew
#print axioms ColdStartV13.SignedAngularOriginalSkew.original_skew_ode

