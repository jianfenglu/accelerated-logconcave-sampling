import ColdStartV13.V13ScheduledGainBHFirstRows
import ColdStartV13.V13GainCSecondHessian

/-! The first and second angular coefficient estimates are on one
genuine signed-center path. Identify the witnesses in the compact
continuous path space before taking any spatial derivatives. -/
namespace ColdStartV13.V13SignedCenterUnique
open Set Finset MeasureTheory
open ColdStartV13.GaussianSobolev ColdStartV13.GibbsCurvature
open ColdStartV13.ImplicitRowVolterra ColdStartV13.ImplicitRowGainKernel ColdStartV13.ImplicitRowKernelExact
open ColdStartV13.ImplicitRowGainNorm ColdStartV13.ImplicitRowBanachSolve
open ColdStartV13.RegSpacePathForces ColdStartV13.RegSpaceForceIdentity
open ColdStartV13.V13GainPhysicalRows ColdStartV13.V13GainPhysicalSolution
open ColdStartV13.V13OrderedGainGeometry ColdStartV13.V13ScheduledGainRows
open ColdStartV13.VisitGrid ColdStartV13.VisitShift
open ColdStartV13.V13GainCPathFromRows ColdStartV13.V13GainCFirstHessian
open ColdStartV13.V13GainCFirstReadPath ColdStartV13.V13GainCPadding
open ColdStartV13.V13GainCOrderedPhysical ColdStartV13.V13GainPhysicalC
open ColdStartV13.V13GainCSecondInverseCuts ColdStartV13.V13GainCSecondHessian
open ColdStartV13.V13ScheduledGainBHFirstRows
open private ColdStartV13.ForceTestedFrechet.prior_scaled_lipschitz from ColdStartV13.ForceTestedFrechet
open private ColdStartV13.V13PosteriorForce.scaled_strongConvexOn from ColdStartV13.V13PosteriorForce
open scoped ContDiff

noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "X" => GainInput (J:=Bool) (ι:=ι)

def IsOrderedCenter (F : V ι→ℝ) (r t θ : ℝ) (Y : X→C(UnitInterval,V ι)) : Prop :=
  let g := orderedGain t θ
  let d : X→L[ℝ] C(UnitInterval,V ι) := gainAffinePath r g
  let w := fun j=>-(r^2) • g j
  ∀ y i, extend (Y y-d y) i = ∫ s,gainKernel w (slope t θ) i s •
    posteriorForce F (extend (width r t θ) s) (extend (Y y) s) ∂pathMeasure

set_option maxHeartbeats 650000 in
theorem ordered_center_unique {U : V ι→ℝ} {κ : ℝ} {a : NNReal} {r t θ : ℝ}
    (hk : 1≤κ) (ha : 0<a) (hr : 0<r) (hr1 : r≤1) (hDisk : t^2+θ^2<1)
    (hsmall : (a:ℝ)*3≤1/8)
    (hsc : StrongConvexOn Set.univ κ⁻¹ U) (hdU : Differentiable ℝ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V ι) (hmode : ∀ x,U x₀≤U x)
    (Y Z : X→C(UnitInterval,V ι))
    (hY : IsOrderedCenter (scaledPotential U a) r t θ Y)
    (hZ : IsOrderedCenter (scaledPotential U a) r t θ Z) : Y=Z := by
  let F := scaledPotential U a
  let g := orderedGain t θ
  let w := fun j=>-(r^2) • g j
  let d : X→L[ℝ] C(UnitInterval,V ι) := gainAffinePath r g
  let W := width r t θ
  have hW (u : UnitInterval) : 0<W u :=
    (width_bounds hr hr1 hDisk u).1.trans_le (width_bounds hr hr1 hDisk u).2.1
  have ha' : (0:ℝ)<a := ha
  have hLF := ColdStartV13.ForceTestedFrechet.prior_scaled_lipschitz hdU a hLip
  have hdF : Differentiable ℝ F :=
    hdU.comp (show Differentiable ℝ (fun x : V ι=>Real.sqrt (a:ℝ) • x) by fun_prop)
  have hF : ContDiff ℝ 1 F := contDiff_one_iff_fderiv.mpr ⟨hdF,hLF.continuous⟩
  have hSF : StrongConvexOn Set.univ ((a:ℝ)*κ⁻¹) F :=
    ColdStartV13.V13PosteriorForce.scaled_strongConvexOn ha'.le hsc
  have hCV : ConvexOn ℝ Set.univ F := strongConvexOn_zero.mp (hSF.mono (by positivity))
  have hInt : Integrable (fun z=>Real.exp (-F z)) volume :=
    scaled_integrable ha'
      (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le hk)) hsc hdU.continuous x₀ hmode)
  let B := gainOperator (E:=V ι) w (slope t θ) (slope_integrable t θ)
  have hMass : (∑ j,‖w j‖ * ∫ s in Icc (0:ℝ) 1,|slope t θ j s|)≤3 := by
    refine (signed_kernel_mass hr t θ).trans ?_
    have hr₂ : r^2≤1 := pow_le_one₀ hr.le hr1
    have hsum : 0≤t^2+θ^2 := by positivity
    exact (mul_le_mul hr₂ hDisk.le hsum zero_le_one).trans (by norm_num)
  have hB : ‖B‖₊≤3 := by
    exact_mod_cast (gainOperator_norm_le (E:=V ι) w (slope t θ) (slope_integrable t θ)).trans hMass
  let Q := pathForce F hInt W hW
  let G := B ∘ Q
  have hG : LipschitzWith (3*(2*a)) G :=
    (B.lipschitzWith.weaken hB).comp (pathForce_Lipschitz F ha hF hCV hLF hInt W hW)
  have hc : (3:NNReal)*(2*a)<1 := by
    have h : (3:ℝ)*(2*(a:ℝ))<1 := by nlinarith
    exact_mod_cast h
  have hfixed (P : X→C(UnitInterval,V ι)) (hP : IsOrderedCenter F r t θ P) (y : X) :
      Function.IsFixedPt (fun v=>d y+G v) (P y) := by
    have hEq : P y-d y=B (Q (P y)) := by
      apply ContinuousMap.ext
      intro u
      have hproj : projIcc (0:ℝ) 1 zero_le_one (u:ℝ)=u :=
        Subtype.ext (congrArg Subtype.val (projIcc_of_mem zero_le_one u.2))
      have h := hP y (u:ℝ)
      change (P y-d y) (projIcc (0:ℝ) 1 zero_le_one (u:ℝ)) =
        ∫ s,gainKernel w (slope t θ) (u:ℝ) s • extend (Q (P y)) s ∂pathMeasure at h
      rw [← gainOperator_kernel w (slope t θ) (slope_integrable t θ),hproj] at h
      exact h
    exact (sub_eq_iff_eq_add'.mp hEq).symm
  funext y
  exact (contraction G hG hc (d y)).fixedPoint_unique' (hfixed Y hY y) (hfixed Z hZ y)

set_option maxHeartbeats 450000 in
theorem scheduled_ordered_center_unique {U : V ι→ℝ} {κ : ℝ} {A K N : ℕ}
    (hk : 1≤κ) (hK : 1≤K) (hn : 2≤Precision.n A K) (hA : 5≤A)
    (hsc : StrongConvexOn Set.univ κ⁻¹ U) (hdU : Differentiable ℝ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V ι) (hmode : ∀ x,U x₀≤U x)
    {r δ : ℝ} (row : VisitScales.InScope (Precision.q A K) N r δ)
    (p : ℕ) (L v z : ℝ) (hL : 2≤L) (hv : v∈Icc (0:ℝ) 1) (hz : z∈Icc (0:ℝ) 1)
    (Y Z : X→C(UnitInterval,V ι)) :
    let a : NNReal := ⟨Precision.a A K,(Precision.a_pos hK).le⟩
    let R := VisitScales.R (Precision.q A K) (r*δ)
    let t := time p R v
    let θ := tilt R L z
    IsOrderedCenter (scaledPotential U a) r t θ Y →
    IsOrderedCenter (scaledPotential U a) r t θ Z → Y=Z := by
  intro a R t θ hY hZ
  obtain ⟨hq,hq1,_⟩ := VisitScales.schedule_q hK hn
  obtain ⟨hr,hr1,hδ,hcap,_⟩ := row.bounds hq hq1
  obtain ⟨_,hR1,_⟩ := VisitScales.one_step hq hq1 (mul_pos hr (by linarith : 0<δ)) hcap
  have hR : 0<R := VisitScales.R_pos hq (r*δ)
  have hDisk : t^2+θ^2<1 := (graded_gain_disk p hR hR1 hL hv hz).1
  exact ordered_center_unique hk (show 0<a from Precision.a_pos hK) hr hr1 hDisk
    (manuscript_kernel_small hK hn hA) hsc hdU hLip x₀ hmode Y Z hY hZ

set_option maxHeartbeats 650000 in
/-- One actual center supplies the first B/H row estimates and the second
H/U cuts, with the original signed schedule and no witness mismatch. -/
theorem scheduled_same_center_first_second {U : V ι→ℝ} {κ : ℝ} {A K N : ℕ}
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
    let ρ := radial t θ
    let F := scaledPotential U a
    ∃ Y : X→C(UnitInterval,V ι), ContDiff ℝ ω Y ∧ IsOrderedCenter F r t θ Y ∧
      AngularRows (a:ℝ) r ρ
        (fun y s=>fderiv ℝ (fun z=>posteriorForce F (extend (width r t θ) s) (extend (Y z) s)) y)
        (fun y s=>fderiv ℝ (posteriorForce F (extend (width r t θ) s)) (extend (Y y) s)) ∧
      (∀ s,
        let H := padHessian (none : Option Bool) F (extend (width r t θ) s)
          (fun y=>extend (Y y) s)
        ContDiff ℝ ω H ∧ ∀ x,secondCuts ρ H x (528*(a:ℝ))) ∧
      (∀ s,
        let U₁ := fun y=>prefixOperator observationMeasure r
          (fun j=>padGain (orderedDg (ι:=ι) t θ j))
          (fun j=>fderiv ℝ (actualPaddedQ F (width r t θ) Y j) y) s
        ContDiff ℝ ω U₁ ∧ ∀ x,secondCuts ρ U₁ x (393216*(a:ℝ)*r^2)) := by
  intro a R t θ ρ F
  obtain ⟨Y,hY,hEqY,hBH⟩ := scheduled_actual_BH_first_rows hk hK hn hA hsc hdU hLip
    x₀ hmode row p L v z hL hv hz
  obtain ⟨Z,_,hEqZ,hH₂,hU₂⟩ := scheduled_actual_HU_second_rows hk hK hn hA hsc hdU hLip
    x₀ hmode row p L v z hL hv hz
  have hYZ := scheduled_ordered_center_unique hk hK hn hA hsc hdU hLip x₀ hmode row p L v z
    hL hv hz Y Z hEqY hEqZ
  subst Z
  exact ⟨Y,hY,hEqY,hBH,hH₂,hU₂⟩

end
end ColdStartV13.V13SignedCenterUnique

#print axioms ColdStartV13.V13SignedCenterUnique.ordered_center_unique
#print axioms ColdStartV13.V13SignedCenterUnique.scheduled_ordered_center_unique
#print axioms ColdStartV13.V13SignedCenterUnique.scheduled_same_center_first_second
