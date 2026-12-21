import ColdStartV13.V13OrderedGainGeometry

/-! Actual Appendix A row bound at every gain/angle point of the
selected table, with the true two-leg kernel, width and L₀=3. -/

namespace ColdStartV13.V13ScheduledGainRows

open Set MeasureTheory Finset
open ColdStartV13.GaussianSobolev ColdStartV13.CumulantMajorant
open ColdStartV13.GibbsCurvature ColdStartV13.ImplicitRowLeastBudget
open ColdStartV13.ImplicitRowBlockLift ColdStartV13.ImplicitRowFiniteRecurrence
open ColdStartV13.ImplicitRowVolterra ColdStartV13.ImplicitRowKernelExact
open ColdStartV13.ImplicitRowGainKernel ColdStartV13.RegSpaceForceIdentity
open ColdStartV13.V13GainPhysicalRows ColdStartV13.V13GainPhysicalSolution
open ColdStartV13.V13OrderedGainGeometry
open ColdStartV13.VisitShift ColdStartV13.VisitGrid
open scoped ContDiff

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

set_option maxHeartbeats 1200000 in
/-- Genuine positive-width continuum row estimate at every point of
the actual graded table. Radius and speed come from an in-scope row.
The gain and angular coordinates are exactly VisitGrid.time/tilt.
The reference is H=aI, not the distinct anisotropic sum-H use. -/
theorem scheduled_ordered_gain_rows {U : V ι→ℝ} {κ : ℝ} {A K N : ℕ}
    (hk : 1≤κ) (hK : 1≤K) (hn : 2≤Precision.n A K) (hA : 5≤A)
    (hsc : StrongConvexOn Set.univ κ⁻¹ U) (hdU : Differentiable ℝ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V ι) (hmode : ∀ x,U x₀≤U x)
    {r δ : ℝ} (row : VisitScales.InScope (Precision.q A K) N r δ)
    (p : ℕ) (L v z : ℝ) (hL : 2≤L) (hv : v∈Icc (0:ℝ) 1) (hz : z∈Icc (0:ℝ) 1) :
    let a : NNReal := ⟨Precision.a A K,(Precision.a_pos hK).le⟩
    let R := VisitScales.R (Precision.q A K) (r*δ)
    let t := time p R v
    let θ := tilt R L z
    let h := r*radial t θ
    let g := orderedGain t θ
    let d : GainInput (J:=Bool) (ι:=ι)→L[ℝ] C(UnitInterval,V ι) := gainAffinePath r g
    let w := fun j=>-(r^2) • g j
    ∃ Y : GainInput (J:=Bool) (ι:=ι)→C(UnitInterval,V ι), ContDiff ℝ ω Y ∧
      (∀ y i, extend (Y y-d y) i = ∫ s,gainKernel w (slope t θ) i s •
        posteriorForce (scaledPotential U a) (extend (width r t θ) s) (extend (Y y) s)
        ∂pathMeasure) ∧
      ∀ (out : Option Bool) x (k : ℕ),0<k →
        ((a:ℝ)*3)*(16*r)^k*h/h^k ∈ budgetSet
          (rowTensor (fun y t=>includeBlock out (extend (Y y) t))
            (fun y t=>includeBlock out (extend (d y) t)) x k)
          (fun _ w=>Real.sqrt (energy w)) := by
  intro a R t θ h g d w
  obtain ⟨hq,hq1,_⟩ := VisitScales.schedule_q hK hn
  obtain ⟨hr,hr1,hδ,hcap,_⟩ := row.bounds hq hq1
  obtain ⟨_,hR1,_⟩ := VisitScales.one_step hq hq1 (mul_pos hr (by linarith : 0<δ)) hcap
  have hR : 0<R := VisitScales.R_pos hq (r*δ)
  have hDisk : t^2+θ^2<1 := (graded_gain_disk p hR hR1 hL hv hz).1
  have hw := width_bounds hr hr1 hDisk
  have hh : 0<h := (hw ⟨0,by norm_num⟩).1
  have hMass : (∑ j,‖w j‖ * ∫ s in Icc (0:ℝ) 1,|slope t θ j s|)≤3 := by
    refine (signed_kernel_mass hr t θ).trans ?_
    have hr2 : r^2≤1 := pow_le_one₀ hr.le hr1
    have hsum : 0≤t^2+θ^2 := by positivity
    exact ((mul_le_mul hr2 hDisk.le hsum zero_le_one).trans (by norm_num))
  have hSmall : (a:ℝ)*(3:NNReal)≤1/8 := by
    exact manuscript_kernel_small hK hn hA
  obtain ⟨Y,hY,hEq,hB⟩ := gain_center_solution_and_budget hk (show 0<a from Precision.a_pos hK)
    hr hh hsc hdU hLip x₀ hmode (width r t θ) (fun u=>(hw u).2.1) (fun u=>(hw u).2.2)
    g (orderedGain_bound hDisk.le) (slope t θ) (slope_integrable t θ)
    (L:=3) hSmall hMass
  refine ⟨Y,hY,hEq,fun out x k hkn=>?_⟩
  have hCoeff : 8*(2*r)=16*r := by ring
  simpa only [hCoeff,NNReal.coe_ofNat] using hB out x k hkn

end
end ColdStartV13.V13ScheduledGainRows
