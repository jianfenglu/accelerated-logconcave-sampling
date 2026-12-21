import ColdStartV13.VisitCoefficientDerivativeStencils
import ColdStartV13.VisitGaussianPhysicalStencilCore
namespace ColdStartV13.VisitCoefficientTrueVelocityStripe
open Set Filter Finset MeasureTheory ProbabilityTheory Real
open ColdStartV13.GaussianSobolev ColdStartV13.QuadratureTensor ColdStartV13.QuadratureTail
open ColdStartV13.VisitCoefficients ColdStartV13.VisitGrid ColdStartV13.GainAngleRead
open ColdStartV13.VisitGaussianJointStencilChart ColdStartV13.GainAngleFlow
open scoped ContDiff Topology
noncomputable section
variable {ι:Type} [Fintype ι]
local notation "E"=>V ι
local notation "Z"=>E×E
local notation "P"=>ℝ×ℝ×Z

/-- Differentiate the true graded spatial primitive on a straight line in the seed.
This does not extend the selected clock beyond either end of its physical time window. -/
theorem seed (A:ℝ→ℝ→E→E→E) (f:ℝ→E→E) (p:ℕ) {r R L b:ℝ} (hr:0<r) (x:E)
    (hf:ContDiffOn ℝ 1 (Function.uncurry f) (Ioi (0:ℝ) ×ˢ (univ:Set E)))
    (hA:ContDiffOn ℝ 1 (fun q:AngleState E=>A q.1 q.2.1 q.2.2.1 q.2.2.2) (Ioo (-b) b ×ˢ univ))
    (dom:∀v∈unit,∀y:Z,(v,1/2,y)∈domain p R L b)
    (φ:E→E) (hφ:ContDiff ℝ 1 φ)
    (hP:∀y:Z,(∫v in (0:ℝ)..1,gradeWeight p R v • row A f p r R L x (v,1/2,y))=r⁻¹ • (y.1-φ y.1))
    (y V:Z):
    (∫v in (0:ℝ)..1,gradeWeight p R v • fderiv ℝ (row A f p r R L x) (v,1/2,y) (0,0,V))=
        r⁻¹ • (V.1-fderiv ℝ φ y.1 V.1) := by
  let F₀:=row A f p r R L x
  let z:=fun t:ℝ=>y+t • V
  let m:=fun q:ℝ×ℝ=>(q.2,(1/2:ℝ),z q.1)
  let S:=Icc ((0:ℝ)-1) (0+1) ×ˢ unit
  let F:=fun t v=>gradeWeight p R v • F₀ (v,1/2,z t)
  let D:=fun t v=>gradeWeight p R v • fderiv ℝ F₀ (v,1/2,z t) (0,0,V)
  have hm:Continuous m:=by dsimp [m,z];fun_prop
  have hi:MapsTo m S (domain p R L b):=fun _ h=>dom _ h.2 _
  have hC:=row_c1 A f p (R:=R) (L:=L) hr x hf hA
  have hc:ContinuousOn (fun q:ℝ×ℝ=>F q.1 q.2) S:=
    ((grade_cont p R).comp continuous_snd).continuousOn.smul (hC.continuousOn.comp hm.continuousOn hi)
  have hd:ContinuousOn (fun q:ℝ×ℝ=>D q.1 q.2) S:=
    ((grade_cont p R).comp continuous_snd).continuousOn.smul (((hC.continuousOn_fderiv_of_isOpen (domain_open p R L b) le_rfl).clm_apply continuousOn_const).comp hm.continuousOn hi)
  have dz(t:ℝ):HasDerivAt z V t:=by simpa only [z,id_eq,one_smul] using ((hasDerivAt_id t).smul_const V).const_add y
  have HH:=VisitGaussianCompactSlopeIntegral.actual F D 0 1 (by norm_num) hc hd (fun t _ v hv=>by
    have ee:=((hC _ (dom v hv (z t))).contDiffAt ((domain_open p R L b).mem_nhds (dom v hv (z t)))).differentiableAt one_ne_zero
    have HH:=ee.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t v).prodMk ((hasDerivAt_const t (1/2:ℝ)).prodMk (dz t)))
    rw [show (fun x=>F x v)=gradeWeight p R v • (row A f p r R L x ∘ fun x=>(v,(1/2:ℝ),z x)) from rfl]
    exact HH.const_smul (gradeWeight p R v))
  have eP:(fun t=>∫v in (0:ℝ)..1,F t v)=fun t=>r⁻¹ • ((z t).1-φ (z t).1):=funext (fun t=>hP (z t))
  rw [eP] at HH
  have he:z 0=y:=by simp [z]
  have hs0:HasDerivAt (fun t=>(z t).1) V.1 0:=(dz 0).fst
  have hs1:HasDerivAt (fun t=>φ (z t).1) (fderiv ℝ φ (z 0).1 V.1) 0:=by
    simpa only [Function.comp_def] using ((hφ.differentiable (by norm_num) (z 0).1).hasFDerivAt.comp_hasDerivAt 0 hs0)
  have h:HasDerivAt (fun t=>r⁻¹ • ((z t).1-φ (z t).1)) (r⁻¹ • (V.1-fderiv ℝ φ (z 0).1 V.1)) 0:=by
    rw [show (fun t=>r⁻¹ • ((z t).1-φ (z t).1))=r⁻¹ • ((fun t=>(z t).1)-(fun t=>φ (z t).1)) from rfl]
    exact (hs0.sub hs1).const_smul r⁻¹
  simpa only [D,he] using HH.unique h

theorem base_clock (A:ℝ→ℝ→E→E→E) (f:ℝ→E→E) (p:ℕ) {r R L b:ℝ} (hr:0<r) (x:E)
    (hf:ContDiffOn ℝ 1 (Function.uncurry f) (Ioi (0:ℝ) ×ˢ (univ:Set E)))
    (hA:ContDiffOn ℝ 1 (fun q:AngleState E=>A q.1 q.2.1 q.2.2.1 q.2.2.2) (Ioo (-b) b ×ˢ univ))
    (dom:∀v∈unit,∀y:Z,(v,1/2,y)∈domain p R L b)
    (φ:E→E) (hφ:ContDiff ℝ 1 φ)
    (hP:∀y:Z,(∫v in (0:ℝ)..1,gradeWeight p R v • row A f p r R L x (v,1/2,y))=r⁻¹ • (y.1-φ y.1))
    (z:ℝ→Z) (u:ℝ) (V:Z) (hz:HasDerivAt z V u):
    (∫v in (0:ℝ)..1,gradeWeight p R v • deriv (fun t=>row A f p r R L x (v,1/2,z t)) u)=
       r⁻¹ • (V.1-fderiv ℝ φ (z u).1 V.1):=by
  rw [←seed A f p hr x hf hA dom φ hφ hP (z u) V]
  apply intervalIntegral.integral_congr
  intro v hv
  have hv':v∈unit:=by simpa only [Set.uIcc_of_le zero_le_one,unit] using hv
  have h:=((row_c1 A f p (R:=R) (L:=L) hr x hf hA _ (dom v hv' (z u))).contDiffAt ((domain_open p R L b).mem_nhds (dom v hv' (z u)))).differentiableAt one_ne_zero
  have hh:HasDerivAt (fun t=>row A f p r R L x (v,1/2,z t)) (fderiv ℝ (row A f p r R L x) (v,1/2,z u) (0,0,V)) u:=
    by simpa only [Function.comp_def] using h.hasFDerivAt.comp_hasDerivAt u ((hasDerivAt_const u v).prodMk ((hasDerivAt_const u (1/2:ℝ)).prodMk hz))
  exact congrArg (fun y:E=>gradeWeight p R v • y) hh.deriv
end
end ColdStartV13.VisitCoefficientTrueVelocityStripe
#print axioms ColdStartV13.VisitCoefficientTrueVelocityStripe.seed
#print axioms ColdStartV13.VisitCoefficientTrueVelocityStripe.base_clock

