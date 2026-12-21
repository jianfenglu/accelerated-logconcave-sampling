import ColdStartV13.V13SignedAngularMaterialTools
import ColdStartV13.GainActualForwardClock
open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace
open scoped Topology
open ColdStartV13.GainPath ColdStartV13.GainCenterField
open ColdStartV13.GainActualForwardClock ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
namespace ColdStartV13.SignedAngularReadoutSmooth
noncomputable section
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

/-- All finite derivatives of the literal posterior readout jointly
in both signed gains, physical center, and two observed noise rows. -/
theorem joint_readout_smooth {U:E→ℝ} {κ a r c:ℝ} (N:ℕ)
    (hk:1≤κ) (ha:0<a) (hr:0<r)
    (hU:ContDiff ℝ 1 U) (hsc:StrongConvexOn univ κ⁻¹ U)
    (hLip:∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀:E) (hmode:∀x,U x₀≤U x)
    (p:Gain×State E) (hp:p.1∈disk) :
    let F:=scaledPotential U a
    ContDiffAt ℝ N (fun q:Gain×State E=>pairForce (gibbs F) F r (c • q.2.1) q.1 q.2.2) p := by
  intro F
  let L:=fun q:Gain×State E=>(r*radius q.1,c • q.2.1+r • (q.1.1 • q.2.2.1+q.1.2 • q.2.2.2))
  have hρ:0<1-(p.1.1^2+p.1.2^2):=sub_pos.mpr hp
  have hL1:ContDiffAt ℝ N (fun q:Gain×State E=>r*radius q.1) p:=by
    unfold radius
    exact contDiffAt_const.mul ((show ContDiffAt ℝ N (fun q:Gain×State E=>1-(q.1.1^2+q.1.2^2)) p by fun_prop).sqrt hρ.ne')
  have hL2:ContDiffAt ℝ N (fun q:Gain×State E=>c • q.2.1+r • (q.1.1 • q.2.2.1+q.1.2 • q.2.2.2)) p:=by fun_prop
  have hL:ContDiffAt ℝ N L p:=hL1.prodMk hL2
  have hs:0<(L p).1:=mul_pos hr (Real.sqrt_pos.mpr hρ)
  have hJ:=actual_meanForce_joint_smooth hk ha hU hsc hLip x₀ hmode N
  have hov: IsOpen (Ioi (0:ℝ) ×ˢ (univ:Set E)):=isOpen_Ioi.prod isOpen_univ
  exact (hJ.contDiffAt (hov.mem_nhds ⟨hs,trivial⟩)).comp p hL
end
end ColdStartV13.SignedAngularReadoutSmooth
#print axioms ColdStartV13.SignedAngularReadoutSmooth.joint_readout_smooth

