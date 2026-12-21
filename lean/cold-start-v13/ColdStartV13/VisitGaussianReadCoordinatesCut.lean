import ColdStartV13.VisitGaussianPhysicalStencilCore
import ColdStartV13.VisitGaussianFitNumericSupport

open Set Filter
open scoped Topology ContDiff
open ColdStartV13.GaussianSobolev ColdStartV13.GainAngleFlow
open ColdStartV13.QuadratureTensor ColdStartV13.VisitGrid ColdStartV13.VisitGaussianJointStencilChart

namespace ColdStartV13.VisitGaussianReadCoordinates
noncomputable section
variable {ι:Type} [Fintype ι]
local notation "E"=>V ι
local notation "Z"=>E×E

/-- The signed-tilt scalar jet is the coordinate of the physical
vector midpoint derivative, evaluated on the fixed same pair of seeds.
The derivative is relative to the exact closed cube. -/
theorem tilt_on_tape (A:ℝ→ℝ→E→E→E) (f:ℝ→E→E) (p:ℕ) {r R L b:ℝ}
    (hr:0<r) (x:E)
    (hf:ContDiffOn ℝ 1 (Function.uncurry f) (Ioi (0:ℝ) ×ˢ (univ:Set E)))
    (hAC:ContDiffOn ℝ 1 (fun q:AngleState E=>A q.1 q.2.1 q.2.2.1 q.2.2.2) (Ioo (-b) b ×ˢ univ))
    (v c:ℝ) (hc:c∈unit) (z:Z) (hd:(v,c,z)∈domain p R L b) (i:ι):
    derivWithin (fun a=>row A f p r R L x (v,a,z) i) unit c=
      tiltSlope A f p r R L x (v,c,z) i:=by
  rcases z with ⟨w,g⟩
  let π:E→L[ℝ]ℝ:=PiLp.proj (𝕜:=ℝ) 2 (fun _ : ι=>ℝ) i
  have hh:=tiltSlope_deriv A f p hr x hf hAC v c w g hd
  exact (π.hasFDerivAt.comp_hasDerivAt c hh).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc (by norm_num:(0:ℝ)<1) c hc)

/-- An actual pointwise clock derivative projects to the same
scalar derivativeWithin, including both clock endpoints and without
assuming any regular extension outside the true orbit's clock window. -/
theorem clock_on_tape (A:ℝ→ℝ→E→E→E) (f:ℝ→E→E) (p:ℕ) {r R L b:ℝ}
    (hr:0<r) (x:E)
    (hf:ContDiffOn ℝ 1 (Function.uncurry f) (Ioi (0:ℝ) ×ˢ (univ:Set E)))
    (hAC:ContDiffOn ℝ 1 (fun q:AngleState E=>A q.1 q.2.1 q.2.2.1 q.2.2.2) (Ioo (-b) b ×ˢ univ))
    (u v c:ℝ) (hu:u∈unit) (P:ℝ→Z) (D:Z) (hP:HasDerivAt P D u)
    (hd:(v,c,P u)∈domain p R L b) (i:ι):
    (derivWithin (fun a=>row A f p r R L x (v,c,P a)) unit u) i=
      derivWithin (fun a=>row A f p r R L x (v,c,P a) i) unit u:=by
  let π:E→L[ℝ]ℝ:=PiLp.proj (𝕜:=ℝ) 2 (fun _ : ι=>ℝ) i
  have hR:HasFDerivAt (row A f p r R L x) (fderiv ℝ (row A f p r R L x) (v,c,P u)) (v,c,P u):=
    (((row_c1 A f p hr x hf hAC).contDiffAt
      ((domain_open p R L b).mem_nhds hd)).differentiableAt one_ne_zero).hasFDerivAt
  have hG:HasDerivAt (fun a:ℝ=>(v,c,P a)) (0,0,D) u:=
    (hasDerivAt_const u v).prodMk ((hasDerivAt_const u c).prodMk hP)
  have h:=hR.comp_hasDerivAt u hG
  have hu':UniqueDiffWithinAt ℝ unit u:=uniqueDiffOn_Icc (by norm_num:(0:ℝ)<1) u hu
  have e:derivWithin (fun a=>row A f p r R L x (v,c,P a)) unit u=
      fderiv ℝ (row A f p r R L x) (v,c,P u) (0,0,D):=h.hasDerivWithinAt.derivWithin hu'
  rw [e]
  exact ((π.hasFDerivAt.comp_hasDerivAt u h).hasDerivWithinAt.derivWithin hu').symm
end
end ColdStartV13.VisitGaussianReadCoordinates

#print axioms ColdStartV13.VisitGaussianReadCoordinates.tilt_on_tape
#print axioms ColdStartV13.VisitGaussianReadCoordinates.clock_on_tape

namespace ColdStartV13.VisitGaussianScheduleCut
noncomputable section

/-- Only the two adjacent signed orders L−1,L enter the envelope;
the u-jet donor requests 2L−1 internal derivatives, not more than 2L. -/
theorem actual {K A L m:ℕ} (hK:2≤K) (hA:4≤A) (hL:34≤L) (hLK:L≤K^3)
    (hm:m=K^A):
    let k:=L-5
    let N:=2*L-1
    k+4=L-1 ∧ k+5=L ∧ 2*(k+4)+1=N ∧ N≤2*L ∧
      2*L≤m ∧ 2*(k+4)≤m ∧ L≤2*(2*(k-6)-k):=by
  intro k N
  have hM:2*L≤m:=by
    rw [hm]
    calc _≤2*K^3:=Nat.mul_le_mul_left _ hLK
         _≤K*K^3:=Nat.mul_le_mul_right _ hK
         _=K^4:=by rw [←pow_succ']
         _≤_:=Nat.pow_le_pow_right (by omega) hA
  dsimp only [k,N]
  omega
end
end ColdStartV13.VisitGaussianScheduleCut

#print axioms ColdStartV13.VisitGaussianScheduleCut.actual
