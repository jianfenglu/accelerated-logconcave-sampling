import ColdStartV13.V13SignedAngularSpatialInverseSeries
import ColdStartV13.V13SignedAngularInverseJets
open Set Filter
open scoped Topology
open ColdStartV13.SignedAngularSpatialInverseSeries
namespace ColdStartV13.SignedAngularAffineInverse
noncomputable section
variable {W P:Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
local notation "R"=>W→L[ℝ]W

omit [CompleteSpace W] in
theorem fderiv_obs (Q:W→P) (L:P→L[ℝ]W) (x:W) (hQ:DifferentiableAt ℝ Q x) :
    fderiv ℝ (fun p=>p-L (Q p)) x=(1:R)-L.comp (fderiv ℝ Q x) :=
  ((hasFDerivAt_id x).sub (L.hasFDerivAt.comp x hQ.hasFDerivAt)).fderiv

omit [CompleteSpace W] in
theorem ringInverse_agree (D:R) (hD:D.IsInvertible):Ring.inverse D=D.inverse:=by
  obtain ⟨e,rfl⟩:=hD
  rw [show (e:R)=↑(ContinuousLinearEquiv.toUnit e) from rfl,Ring.inverse_unit]
  exact (ContinuousLinearMap.inverse_equiv e).symm

/-- The physical inverse of a signed linear-prefix readout has
a centered Neumann expansion; the perturbed tensor is the
actual differential of Q, not a quadratic approximation. -/
theorem centered_inverse (Q:W→P) (L:P→L[ℝ]W) (x:W) (hQ:ContDiffAt ℝ 2 Q x)
    (hI:(fderiv ℝ (fun p=>p-L (Q p)) x).IsInvertible):
    let D:=fun p=>fderiv ℝ (fun z=>z-L (Q z)) p
    let J₀:=(D x).inverse
    let T:=fun p=>J₀.comp (L.comp (fderiv ℝ Q p-fderiv ℝ Q x))
    T x=0 ∧ (fun p=>(D p).inverse)=ᶠ[𝓝 x](fun p=>Ring.inverse (1-T p)*J₀):=by
  intro D J₀ T
  have hD:ContDiffAt ℝ 1 D x:=
    (contDiffAt_id.sub (L.contDiff.contDiffAt.comp x hQ)).fderiv_right (m:=1) (by norm_num)
  have hEv:∀ᶠ y in 𝓝 x,DifferentiableAt ℝ Q y:=
    (hQ.eventually (by norm_num)).mono (fun y hy=>hy.differentiableAt (by norm_num))
  obtain ⟨e,he⟩:=hI
  let U:Rˣ:=ContinuousLinearEquiv.toUnit e
  have hu:D x=U:=he.symm
  have hi:(D x).IsInvertible:=⟨e,he⟩
  have hJ:((↑U⁻¹):R)=J₀:=by
    change (e.symm:W→L[ℝ]W)=(fderiv ℝ (fun p=>p-L (Q p)) x).inverse
    rw [←he,ContinuousLinearMap.inverse_equiv]
  have heq:(fun p=>Ring.inverse (D p))=ᶠ[𝓝 x](fun p=>Ring.inverse (1-((1:R)-(↑U⁻¹:R)*D p))*(↑U⁻¹:R)):=
    recenter_inverse D x hD.continuousAt U hu
  refine ⟨by simp [T],?_⟩
  filter_upwards [heq,hEv,hD.continuousAt.eventually hi.eventually_nhds] with y hE hY hiy
  rw [←ringInverse_agree (D y) hiy]
  have h₀:D x=1-L.comp (fderiv ℝ Q x):=fderiv_obs Q L x (hQ.differentiableAt (by norm_num))
  have h₁:D y=1-L.comp (fderiv ℝ Q y):=fderiv_obs Q L y hY
  have hm:J₀*(D x)=1:=hi.inverse_comp_self
  have hT:(1:R)-J₀*D y=T y:=by
    rw [←hm,←mul_sub,h₀,h₁]
    change J₀*((1:R)-L.comp (fderiv ℝ Q x)-(1-L.comp (fderiv ℝ Q y)))=
       J₀*(L.comp (fderiv ℝ Q y-fderiv ℝ Q x))
    rw [ContinuousLinearMap.comp_sub]
    congr 1
    abel
  rwa [hJ,hT] at hE
end
end ColdStartV13.SignedAngularAffineInverse
#print axioms ColdStartV13.SignedAngularAffineInverse.centered_inverse

