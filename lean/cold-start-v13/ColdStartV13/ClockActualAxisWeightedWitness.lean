import ColdStartV13.ClockAxisEndpoint
import ColdStartV13.GainAxisPhysicalWeightedWitness
import ColdStartV13.ClockAllSlotMatrixProduct
import ColdStartV13.ClockActualAxisWeightedEndpoints
import ColdStartV13.ClockFittedAllSlots
import ColdStartV13.GainAxisNativeJacobianSmooth

/-! Actual normalized horizontal terminal Jacobians supplied to the
matrix inverse lemma. Center and Gaussian slots use their different
physical units. -/
namespace ColdStartV13.ClockActualAxisWeightedWitness
open Set Finset
open ColdStartV13.GaussianSobolev ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open ColdStartV13.GainAxisNativeJacobian ColdStartV13.GainAxisPhysicalWeightedWitness
open ColdStartV13.ImplicitRowBlockLift ColdStartV13.ClockMatrixEndpoint
open ColdStartV13.ClockMatrixInverse ColdStartV13.ClockAxisEndpoint
open scoped ContDiff
open MeasureTheory ColdStartV13.V13PosteriorForce ColdStartV13.ImplicitRowVolterra
open ColdStartV13.ImplicitRowKernelExact ColdStartV13.GainAxisSharpGeometry
open ColdStartV13.GainAxisBlockUnits ColdStartV13.V13GainPhysicalRows
open ColdStartV13.ImplicitRowTensorSlots ColdStartV13.CumulantMajorant
open ColdStartV13.GainAxisTestedRestriction ColdStartV13.ClockEndpointTensor
open ColdStartV13.ImplicitRowStarCML ColdStartV13.ImplicitRowTestedSlots
open ColdStartV13.ClockActualAxisWeightedEndpoints (units)
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem units_prod (o q : Option Unit) (r : ℝ) (n : ℕ) :
    (∏ j : Fin (n+1), if jacBlocks o q n (.inr j)=none then r⁻¹ else 1) = units q r := by
  rw [Fin.prod_univ_castSucc]
  simp [jacBlocks,units]

/-- Both tested Gaussian derivatives of the two native Jacobians.
For n≥1 the affine part of the terminal axis was already removed
by the source theorem. ρ=R/2 cancels the entire source width cost. -/
theorem actual_axis_solution_allSlot_banks {U : V ι→ℝ} {κ a r s : ℝ}
    (hk : 1≤κ) (ha : 0<a) (hr : 0<r) (hr1 : r≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn Set.univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V ι) (hmode : ∀ x,U x₀≤U x) (hs : 0<s) (hs1 : s<1)
    (hSmall : a*(r*s)^2≤1/8)
    (S : (V ι×V ι)→ℝ→V ι)
    (hS : ∀ p, S p 0=p.2 ∧ ∀ t∈Icc 0 s, HasDerivWithinAt (S p)
      (-r • meanForce (gibbs (scaledPotential U a)) (scaledPotential U a)
        (r*Real.sqrt (1-t^2)) (p.1+(r*t) • S p t)) (Icc 0 s) t)
    (x w : V ι) (q : Option Unit) (n : ℕ) :
    let R := Real.sqrt (1-s^2)
    let ρ := R/2
    let Z := includeBlock none x+includeBlock (some ()) w
    let F := scaledPotential U a
    let G := fun x w=>S (x,w) s-w
    let K := units q r*(16*a*r^2*s)*((n+1).factorial:ℝ)*8^n
    ∃ Y : GainInput (J:=Unit) (ι:=ι) → C(UnitInterval,V ι),
      (∀ y u, Y y u = (r • projectBlock none y) +
        (r*s*(u:ℝ)) • S (r • projectBlock none y,projectBlock (some ()) y) (s*(u:ℝ))) ∧
      let H := fun v=>∫ t,observationHessian F (extend (radius r s) t)
        (extend (Y (axisUnits r Z)) t) (WithLp.toLp 2 v)/a ∂pathMeasure
      ColdStartV13.ClockAllSlotMatrixProduct.Bound (jetMatrix ρ w (jacMat G q x) n)
        (fun v=>Real.sqrt (H v)) K K := by
  intro R ρ Z F G K
  let o : Option Unit := some ()
  let h := r*R
  let c := ((n+1).factorial:ℝ)*(a*(r*s)*(16*r)^(n+1)*h/h^(n+1))
  have hR : 0<R := Real.sqrt_pos.mpr (by nlinarith [mul_pos (sub_pos.mpr hs1) hs])
  have hρ : 0≤ρ := by dsimp [ρ]; positivity
  have hh : 0<h := mul_pos hr hR
  obtain ⟨Y,hY,hP,hT⟩ := actual_axis_solution_weighted_tests hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1 hSmall S hS o
  have hS := hT Z (n+1) (jacBlocks o q n) (by omega)
  rw [units_prod] at hS
  let H := fun v=>∫ t,observationHessian F (extend (radius r s) t)
    (extend (Y (axisUnits r Z)) t) (WithLp.toLp 2 v)/a ∂pathMeasure
  have hP' : ContDiff ℝ ω (padded G o) := hP
  let T := restrictSlots (coeffTensor (iteratedFDeriv ℝ (n+1) (padded G o) Z)) (jacBlocks o q n)
  have hT' : allTests T (fun _ v=>Real.sqrt (H v)) (units q r*c) := hS.2
  have hB := ColdStartV13.ClockAllSlotMatrixProduct.bound_endpointTensor T
    (fun v=>Real.sqrt (H v)) hS.1 hT'
  refine ⟨Y,hY,?_⟩
  change ColdStartV13.ClockAllSlotMatrixProduct.Bound (jetMatrix ρ w (jacMat G q x) n)
    (fun v=>Real.sqrt (H v)) K K
  rw [jet_native_endpoint ρ G o q x w hP' n]
  have hcalc : ρ^n*(units q r*c)=units q r*(16*a*r^2*s)*((n+1).factorial:ℝ)*8^n := by
    have hrat : (ρ*(16*r))/h=8 := by
      dsimp [ρ,h]
      field_simp [hr.ne',hR.ne']
      ring
    have hpow : ρ^n*(16*r)^(n+1)*h/h^(n+1)=16*r*8^n := by
      rw [pow_succ (16*r),pow_succ h]
      change (ρ^n*((16*r)^n*(16*r)))*h/(h^n*h)=_
      rw [mul_div_mul_right _ _ hh.ne']
      have hp : ((ρ*(16*r))/h)^n = (ρ^n*(16*r)^n)/h^n := by simp only [div_pow,mul_pow]
      have hcomb : (ρ^n*((16*r)^n*(16*r)))/h^n =
          (16*r)*((ρ*(16*r))/h)^n := by rw [hp]; ring
      rw [hcomb,hrat]
    dsimp only [c]
    calc
      _ = units q r*((n+1).factorial:ℝ)*(a*(r*s))*(ρ^n*(16*r)^(n+1)*h/h^(n+1)) := by ring
      _ = _ := by rw [hpow]; ring


  have hScale := hB.smul (ρ^n)
  rw [abs_of_nonneg (pow_nonneg hρ n),hcalc] at hScale
  exact hScale

/-- A single literal quadratic reference shared by every derivative
order and both native blocks. The path is the actual clock's S, not
an independently selected witness for each matrix entry. -/
def actualAxisQuadratic {U : V ι→ℝ} (a r s : ℝ)
    (S : (V ι×V ι)→ℝ→V ι) (x w : V ι) (v : ι→ℝ) : ℝ :=
  ∫ t, let u := projIcc (0:ℝ) 1 zero_le_one t
       observationHessian (scaledPotential U a) (radius r s u)
         (x+(r*s*(u:ℝ)) • S (x,w) (s*(u:ℝ))) (WithLp.toLp 2 v)/a ∂pathMeasure

theorem actual_axis_solution_canonical_banks {U : V ι→ℝ} {κ a r s : ℝ}
    (hk : 1≤κ) (ha : 0<a) (hr : 0<r) (hr1 : r≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn Set.univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V ι) (hmode : ∀ x,U x₀≤U x) (hs : 0<s) (hs1 : s<1)
    (hSmall : a*(r*s)^2≤1/8)
    (S : (V ι×V ι)→ℝ→V ι)
    (hS : ∀ p, S p 0=p.2 ∧ ∀ t∈Icc 0 s, HasDerivWithinAt (S p)
      (-r • meanForce (gibbs (scaledPotential U a)) (scaledPotential U a)
        (r*Real.sqrt (1-t^2)) (p.1+(r*t) • S p t)) (Icc 0 s) t)
    (x w : V ι) (q : Option Unit) (n : ℕ) :
    let ρ := Real.sqrt (1-s^2)/2
    let G := fun x w=>S (x,w) s-w
    let K := units q r*(16*a*r^2*s)*((n+1).factorial:ℝ)*8^n
    ColdStartV13.ClockAllSlotMatrixProduct.Bound (jetMatrix ρ w (jacMat G q x) n)
      (fun v=>Real.sqrt (actualAxisQuadratic (U:=U) a r s S x w v)) K K := by
  intro ρ G K
  obtain ⟨Y,hY,hB⟩ := actual_axis_solution_allSlot_banks hk ha hr hr1 hU hsc hLip x₀
    hmode hs hs1 hSmall S hS x w q n
  let Z := includeBlock none x+includeBlock (some ()) w
  have hx : r • projectBlock none (axisUnits r Z)=x := by
    rw [axisUnits_center hr]
    apply PiLp.ext
    intro i
    simp [Z]
  have hw : projectBlock (some ()) (axisUnits r Z)=w := by
    rw [axisUnits_normal]
    apply PiLp.ext
    intro i
    simp [Z]
  have hY' (t : ℝ) : extend (Y (axisUnits r Z)) t =
      let u := projIcc (0:ℝ) 1 zero_le_one t
      x+(r*s*(u:ℝ)) • S (x,w) (s*(u:ℝ)) := by
    let u := projIcc (0:ℝ) 1 zero_le_one t
    change Y (axisUnits r Z) u = _
    rw [hY,hx,hw]
  have hq (v : ι→ℝ) :
      (∫ t, observationHessian (scaledPotential U a) (extend (radius r s) t)
        (extend (Y (axisUnits r Z)) t) (WithLp.toLp 2 v)/a ∂pathMeasure) =
      actualAxisQuadratic (U:=U) a r s S x w v := by
    unfold actualAxisQuadratic
    congr 1
    funext t
    rw [hY']
    rfl
  change ColdStartV13.ClockAllSlotMatrixProduct.Bound (jetMatrix ρ w (jacMat G q x) n)
    (fun v=>Real.sqrt (∫ t,observationHessian (scaledPotential U a) (extend (radius r s) t)
      (extend (Y (axisUnits r Z)) t) (WithLp.toLp 2 v)/a ∂pathMeasure)) K K at hB
  simpa only [hq] using hB


/-- At each physical origin use the raw derivative bank of the true native
centre/normal Jacobian. This undoes the optional normalized clock scale. -/
theorem actual_axis_solution_raw_bank {U : V ι→ℝ} {κ a r s : ℝ}
    (hk : 1≤κ) (ha : 0<a) (hr : 0<r) (hr1 : r≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn Set.univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V ι) (hmode : ∀ x,U x₀≤U x) (hs : 0<s) (hs1 : s<1)
    (hSmall : a*(r*s)^2≤1/8)
    (S : (V ι×V ι)→ℝ→V ι)
    (hS : ∀ p, S p 0=p.2 ∧ ∀ t∈Icc 0 s, HasDerivWithinAt (S p)
      (-r • meanForce (gibbs (scaledPotential U a)) (scaledPotential U a)
        (r*Real.sqrt (1-t^2)) (p.1+(r*t) • S p t)) (Icc 0 s) t)
    (x w : V ι) (q : Option Unit) (n : ℕ) :
    let ρ := Real.sqrt (1-s^2)/2
    let G := fun x w=>S (x,w) s-w
    let K := units q r*(16*a*r^2*s)*((n+1).factorial:ℝ)*8^n
    let P := (ρ^n)⁻¹*K
    let M := nativeJac G q x
    ContDiff ℝ ω M ∧
    ColdStartV13.ClockAllSlotMatrixProduct.Bound
      (ColdStartV13.ClockFittedAllSlots.rawBank M w n)
      (fun v=>Real.sqrt (actualAxisQuadratic (U:=U) a r s S x w v)) P P := by
  intro ρ G K P M
  obtain ⟨Y,_,hPad,_⟩ := actual_axis_solution_weighted_tests hk ha hr hr1 hU hsc hLip x₀
    hmode hs hs1 hSmall S hS (some () : Option Unit)
  have hP' : ContDiff ℝ ω (padded G (some ())) := hPad
  have hSc := jacMat_smooth G (some ()) q x hP'
  have hM : ContDiff ℝ ω M := by
    apply ColdStartV13.GainAxisNativeJacobianSmooth.contDiff_of_columns
    intro j
    let E := PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι=>ℝ)
    have hC : ContDiff ℝ ω (fun u : V ι=>fun i=>jacMat G q x i j u) := contDiff_pi.mpr (fun i=>hSc i j)
    exact E.symm.contDiff.comp hC
  let B := ColdStartV13.ClockFittedAllSlots.rawBank M w n
  have hb : jetMatrix ρ w (jacMat G q x) n = fun z i j=>ρ^n*B z i j := by
    funext z i j
    change ColdStartV13.ClockProductRows.jet ρ z (jacMat G q x i j) w = _
    rw [jet_eq_scaled_fderiv ρ n z _ (hSc i j) w]
    have hv := ColdStartV13.ClockFittedAllSlots.rawBank_eq_entry_derivative M w n
      (hM.of_le (by simp)) z i j
    exact congrArg (fun t=>ρ^n*t) hv.symm
  have hB := actual_axis_solution_canonical_banks hk ha hr hr1 hU hsc hLip x₀
    hmode hs hs1 hSmall S hS x w q n
  change ColdStartV13.ClockAllSlotMatrixProduct.Bound (jetMatrix ρ w (jacMat G q x) n)
    (fun v=>Real.sqrt (actualAxisQuadratic (U:=U) a r s S x w v)) K K at hB
  rw [hb] at hB
  have hR : 0<Real.sqrt (1-s^2) := Real.sqrt_pos.mpr (by nlinarith [mul_pos (sub_pos.mpr hs1) hs])
  have hp : 0<ρ := div_pos hR two_pos
  exact ⟨hM,hB.unscale (pow_pos hp n)⟩


/-- The exact three native marks used by V08.03, at one common physical
point and on one common integrated Hessian reference. -/
theorem actual_axis_solution_marked_banks {U : V ι→ℝ} {κ a r s : ℝ}
    (hk : 1≤κ) (ha : 0<a) (hr : 0<r) (hr1 : r≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn Set.univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V ι) (hmode : ∀ x,U x₀≤U x) (hs : 0<s) (hs1 : s<1)
    (hSmall : a*(r*s)^2≤1/8)
    (S : (V ι×V ι)→ℝ→V ι)
    (hS : ∀ p, S p 0=p.2 ∧ ∀ t∈Icc 0 s, HasDerivWithinAt (S p)
      (-r • meanForce (gibbs (scaledPotential U a)) (scaledPotential U a)
        (r*Real.sqrt (1-t^2)) (p.1+(r*t) • S p t)) (Icc 0 s) t)
    (x w : V ι) (q : Option Unit) :
    let ρ := Real.sqrt (1-s^2)/2
    let G := fun x w=>S (x,w) s-w
    let M := nativeJac G q x
    let P := fun n : ℕ=>(ρ^n)⁻¹*(units q r*(16*a*r^2*s)*((n+1).factorial:ℝ)*8^n)
    let H := fun v=>Real.sqrt (actualAxisQuadratic (U:=U) a r s S x w v)
    ContDiff ℝ ω M ∧
    ColdStartV13.ClockAllSlotMatrixProduct.Bound
      (ColdStartV13.ClockFittedAllSlots.b0 M w) H (P 0) (P 0) ∧
    ColdStartV13.ClockAllSlotMatrixProduct.Bound
      (ColdStartV13.ClockFittedAllSlots.b1 M w) H (P 1) (P 1) ∧
    ColdStartV13.ClockAllSlotMatrixProduct.Bound
      (ColdStartV13.ClockFittedAllSlots.b2 M w) H (P 2) (P 2) := by
  intro ρ G M P H
  have h (n : ℕ) := actual_axis_solution_raw_bank hk ha hr hr1 hU hsc hLip x₀
    hmode hs hs1 hSmall S hS x w q n
  have hM : ContDiff ℝ ω M := (h 0).1
  exact ⟨hM,ColdStartV13.ClockFittedAllSlots.native_raw_to_banks M w (hM.of_le (by simp))
    H (h 0).2 (h 1).2 (h 2).2⟩


end
end ColdStartV13.ClockActualAxisWeightedWitness
#print axioms ColdStartV13.ClockActualAxisWeightedWitness.actual_axis_solution_allSlot_banks

#print axioms ColdStartV13.ClockActualAxisWeightedWitness.actual_axis_solution_canonical_banks

#print axioms ColdStartV13.ClockActualAxisWeightedWitness.actual_axis_solution_raw_bank

#print axioms ColdStartV13.ClockActualAxisWeightedWitness.actual_axis_solution_marked_banks
