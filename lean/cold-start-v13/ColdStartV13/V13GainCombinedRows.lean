import ColdStartV13.V13PhysicalForceReadout
import ColdStartV13.V13ScheduledGainRows

/-! Preserve the two certificates on one actual signed gain-center witness.
The center derivative is used for the composed physical Hessian in
the first angular C estimate: do not choose a fresh unrelated Y. -/
namespace ColdStartV13.V13GainCombinedRows

open Set MeasureTheory
open ColdStartV13.GaussianSobolev ColdStartV13.CumulantMajorant
open ColdStartV13.GibbsCurvature ColdStartV13.ImplicitRowTaylor
open ColdStartV13.ImplicitRowLeastBudget ColdStartV13.ImplicitRowFiniteRecurrence
open ColdStartV13.ImplicitRowBlockLift ColdStartV13.ImplicitRowBlockHessian
open ColdStartV13.ImplicitRowVolterra ColdStartV13.ImplicitRowKernelExact
open ColdStartV13.ImplicitRowGainKernel ColdStartV13.RegSpaceForceIdentity
open ColdStartV13.RegSpaceGainAffineBudget
open ColdStartV13.V13GainPhysicalRows ColdStartV13.V13GainPhysicalSolution
open ColdStartV13.V13OrderedGainGeometry ColdStartV13.V13ScheduledGainRows
open ColdStartV13.V13PhysicalForceReadout
open ColdStartV13.VisitShift ColdStartV13.VisitGrid
open scoped ContDiff

noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

set_option maxHeartbeats 1450000 in
/-- The genuine signed gain equation and ordinary/tested force caps
belong to the same actual smooth center. For h=rρ, converting the
(j+1)-coefficient to a derivative and scaling by ρ^j/(ar) leaves
the dimension-free bound 32^{j+1}(j+1)!. -/
theorem scheduled_actual_combined_rows {U : V ι→ℝ} {κ : ℝ} {A K N : ℕ}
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
          (rowTensor (fun y s=>includeBlock out (extend (Y y) s))
            (fun y s=>includeBlock out (extend (d y) s)) x k)
          (fun _ w=>Real.sqrt (energy w)) ∧
        (a:ℝ)*(32*r)^k*h/h^k ∈ budgetSet
          (rowTensor (fun y s=>includeBlock out (posteriorForce (scaledPotential U a)
            (extend (width r t θ) s) (extend (Y y) s))) (fun _ _=>0) x k)
          (fun _ w=>Real.sqrt (energy w)) := by
  intro a R t θ h g d w
  obtain ⟨hq,hq1,_⟩ := VisitScales.schedule_q hK hn
  obtain ⟨hr,hr1,hδ,hcap,_⟩ := row.bounds hq hq1
  obtain ⟨_,hR1,_⟩ := VisitScales.one_step hq hq1 (mul_pos hr (by linarith : 0<δ)) hcap
  have hR : 0<R := VisitScales.R_pos hq (r*δ)
  have hDisk : t^2+θ^2<1 := (graded_gain_disk p hR hR1 hL hv hz).1
  have hw := width_bounds hr hr1 hDisk
  have hh : 0<h := (hw ⟨0,by norm_num⟩).1
  obtain ⟨Y,hY,hEq,hB⟩ := scheduled_ordered_gain_rows hk hK hn hA hsc hdU hLip x₀ hmode
    row p L v z hL hv hz
  let gain := fun (s : ℝ) j=>g j (projIcc (0:ℝ) 1 zero_le_one s)
  let read := fun s=>gainAffineCoefficients r (gain s)
  let Ty := fun y s=>extend (Y y) s
  have hT (j : ℝ) : ContDiff ℝ ω (fun y=>Ty y j) := by
    let E : C(UnitInterval,V ι)→L[ℝ]V ι :=
      ContinuousMap.evalCLM ℝ (projIcc (0:ℝ) 1 zero_le_one j)
    exact E.contDiff.comp hY
  have hB' : 0<2*r := by positivity
  have hsmall : (a:ℝ)*3≤1/8 := manuscript_kernel_small hK hn hA
  refine ⟨Y,hY,hEq,fun out x k hk'=>⟨hB out x k hk',?_⟩⟩
  have hRead (y) (s : ℝ) : affineRead (read s) 0 y=extend (d y) s := by
    change scalarRead (read s) y+0=d y (projIcc (0:ℝ) 1 zero_le_one s)
    rw [add_zero]
    exact (gainAffinePath_apply r g y (projIcc (0:ℝ) 1 zero_le_one s)).symm
  have hs (s : ℝ) : energy (fun j=>read s j/(2*r))≤1 :=
    gainAffine_scaled_energy r (gain s) hr (orderedGain_bound hDisk.le (projIcc (0:ℝ) 1 zero_le_one s))
  have hδPhys (m : ℕ) (hm : 0<m) :
      ((a:ℝ)*3)*(8*(2*r))^m*h/h^m ∈ budgetSet (rowTensor
        (fun y j=>includeBlock out (Ty y j))
        (fun y j=>includeBlock out (affineRead (read j) 0 y)) x m)
        (fun _ w=>Real.sqrt (energy w)) := by
    simpa only [Ty,hRead,show 8*(2*r)=16*r by ring] using hB out x m hm
  have h := physical_posterior_force_readout out hk (show 0<a from Precision.a_pos hK)
    hh hB' (by norm_num : (0:ℝ)≤3) hsmall hsc hdU hLip x₀ hmode
    (fun j=>extend (width r t θ) j) (fun j=>(hw (projIcc (0:ℝ) 1 zero_le_one j)).2.1)
    (fun j=>(hw (projIcc (0:ℝ) 1 zero_le_one j)).2.2) Ty hT read (fun _=>0) hs x hδPhys hk'
  simpa only [Ty,show 16*(2*r)=32*r by ring] using h

end
end ColdStartV13.V13GainCombinedRows
