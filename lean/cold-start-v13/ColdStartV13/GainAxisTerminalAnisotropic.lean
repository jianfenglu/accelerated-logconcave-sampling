import ColdStartV13.GainAxisActualAnisotropic
import ColdStartV13.GainAxisTerminalJets
import ColdStartV13.GainAxisIntegratedJets

open private ColdStartV13.ForceTestedFrechet.prior_scaled_lipschitz from ColdStartV13.ForceTestedFrechet

namespace ColdStartV13.GainAxisTerminalAnisotropic
open Set MeasureTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing ColdStartV13.V13PosteriorForce
open ColdStartV13.GainAxisSharpGeometry ColdStartV13.GainAxisSharpFamily ColdStartV13.GainActualAxisVolterra
open ColdStartV13.GainAxisTerminalJets ColdStartV13.GainAxisIntegratedJets ColdStartV13.GainAxisActualAnisotropic
open ColdStartV13.GainAxisVolterraIdentification ColdStartV13.GainActualForwardClock
open ColdStartV13.V13GainPhysicalRows ColdStartV13.V13GainPhysicalSolution
open ColdStartV13.ImplicitRowBlockLift ColdStartV13.ImplicitRowBlockHessian
open ColdStartV13.ImplicitRowVolterra ColdStartV13.ImplicitRowKernelExact ColdStartV13.ImplicitRowGainKernel
open ColdStartV13.ImplicitRowTaylor ColdStartV13.ImplicitRowStarCML ColdStartV13.ImplicitRowPhysicalScale
open ColdStartV13.ImplicitRowTensorSlots ColdStartV13.ImplicitRowTestedSlots
open ColdStartV13.ImplicitRowLeastBudget ColdStartV13.ImplicitRowFiniteRecurrence
open ColdStartV13.RegSpaceForceIdentity ColdStartV13.RegSpaceGainAffineBudget
open scoped ContDiff NNReal

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "X" => GainInput (J:=Unit) (ι:=ι)

set_option maxHeartbeats 1050000 in
/-- The terminal endpoint read cancels r*s without changing
a single anisotropic test of the joint H certificate. -/
theorem terminal_axis_anisotropic_of_center (Y : X→C(UnitInterval,V ι)) (hY : ContDiff ℝ ω Y)
    (E₁ : X→V ι) {r s a h : ℝ} (hr : 0<r) (hs : 0<s)
    (hE : ∀ y, Y y ⟨1,by norm_num⟩ = r • projectBlock none y + (r*s) • E₁ y)
    (z : X) (n : ℕ) (out : Option Unit) (H : (Option Unit×ι→ℝ)→ℝ)
    (hB : (a*(r*s)^2)*(16*r)^n*h/h^n ∈ budgetSet
      (rowTensor (fun y t=>includeBlock out (extend (Y y) t))
        (fun y t=>includeBlock out (extend (gainAffinePath r (column s) y) t)) z n) (fun _=>H)) :
    let Z := fun y : X => includeBlock out (E₁ y-projectBlock (some ()) y)
    allSplits (coeffTensor (jet Z z n)) ((a*(r*s))*(16*r)^n*h/h^n) ∧
      allTests (coeffTensor (jet Z z n)) (fun _=>H) ((a*(r*s))*(16*r)^n*h/h^n) := by
  intro Z
  let de := fun y : X => includeBlock out ((Y y) ⟨1,by norm_num⟩ -
      gainAffinePath r (column s) y ⟨1,by norm_num⟩)
  let Ev : C(UnitInterval,V ι)→L[ℝ]V ι := ContinuousMap.evalCLM ℝ ⟨1,by norm_num⟩
  have hde : ContDiff ℝ ω de := by
    change ContDiff ℝ ω ((includeBlock (ι:=ι) out) ∘
      (fun y : X => Ev (Y y) - Ev (gainAffinePath r (column s) y)))
    exact (includeBlock (ι:=ι) out).contDiff.comp ((Ev.contDiff.comp hY).sub
      (Ev.contDiff.comp (gainAffinePath r (column s) (ι:=ι)).contDiff))
  have hScale : Z = fun y => (r*s)⁻¹ • de y := by
    funext y
    unfold Z de
    rw [hE,axisAffine_eval]
    have h : r*s*((⟨1,by norm_num⟩ : UnitInterval):ℝ) = r*s := mul_one _
    rw [h,add_sub_add_left_eq_sub,← smul_sub,map_smul,smul_smul,
      inv_mul_cancel₀ (mul_pos hr hs).ne',one_smul]
  have hj : coeffTensor (jet Z z n) = fun u => (r*s)⁻¹*coeffTensor (jet de z n) u := by
    have hScale' : Z = rescale (r*s)⁻¹ 1 de 0 := by
      rw [hScale]
      funext y
      simp [rescale]
    rw [hScale',jet_rescale de hde,coeffTensor_smul]
    simp only [one_smul,zero_add,one_pow,mul_one]
  have hOne : projIcc (0:ℝ) 1 zero_le_one 1 = (⟨1,by norm_num⟩ : UnitInterval) := by
    apply Subtype.ext
    exact congrArg Subtype.val (projIcc_of_mem zero_le_one (by norm_num : (1:ℝ) ∈ Icc 0 1))
  have hTensor : rowTensor (fun y t=>includeBlock out (extend (Y y) t))
      (fun y t=>includeBlock out (extend (gainAffinePath r (column s) y) t)) z n 1 =
      coeffTensor (jet de z n) := by
    unfold rowTensor
    congr 2
    funext y
    change includeBlock out (Y y (projIcc (0:ℝ) 1 zero_le_one 1)) -
        includeBlock out (gainAffinePath r (column s) y (projIcc (0:ℝ) 1 zero_le_one 1)) = _
    rw [hOne,← map_sub]
  have hScaled := scaled_controls (hB.2 1).1 (hB.2 1).2
    (show 0≤(r*s)⁻¹ from inv_nonneg.mpr (mul_nonneg hr.le hs.le))
  rw [hTensor,← hj] at hScaled
  have hMul : (r*s)⁻¹*(a*(r*s)^2)=a*(r*s) := by field_simp [hr.ne',hs.ne']
  have hh : (r*s)⁻¹*(a*(r*s)^2*(16*r)^n*h/h^n) =
      a*(r*s)*(16*r)^n*h/h^n := by
    rw [← mul_div_assoc,← mul_assoc,← mul_assoc,hMul]
  rwa [hh] at hScaled

set_option maxHeartbeats 2200000 in
/-- The original true scalar endpoint, not a discretized path,
retains all tested slots against the integrated physical Hessian
along the very same positive-width Volterra trajectory. -/
theorem actual_terminal_axis_anisotropic {U : V ι→ℝ} {κ a r s b e : ℝ}
    (hk : 1≤κ) (ha : 0<a) (hr : 0<r) (hr1 : r≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn Set.univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V ι) (hmode : ∀ x,U x₀≤U x) (hs : 0<s) (hs1 : s<1)
    (hb : s<b) (he : 0<e) (hSmall : a*(r*s)^2≤1/8)
    (A : ℝ→ℝ→V ι→V ι→V ι) (hA₀ : ∀ θ y w,A 0 θ y w=w)
    (hDt : ∀ t∈Ioo (-b) b,∀ θ,|θ|≤e → ∀ y w,
      HasDerivAt (fun v=>A v θ y w)
        (-r • meanForce (gibbs (scaledPotential U a)) (scaledPotential U a)
          (r*Real.sqrt (1-t^2-θ^2)) (y+(r*t) • A t θ y w)) t) :
    let F := scaledPotential U a
    let f := meanForce (gibbs F) F
    let h := r*Real.sqrt (1-s^2)
    let x := fun y : X => r • projectBlock none y
    let W := fun y : X => projectBlock (some ()) y
    let E₁ := fun y : X => A s 0 (x y) (W y)
    ∃ Y Q : X→C(UnitInterval,V ι),
      ContDiff ℝ ω Y ∧ ContDiff ℝ ω Q ∧
      (∀ y u,Y y u=x y+(r*s*(u:ℝ)) • A (s*(u:ℝ)) 0 (x y) (W y)) ∧
      (∀ y u,Q y u=f (radius r s u) (Y y u)) ∧
      (∀ n (z : X) (v : Fin n→X),
        iteratedFDeriv ℝ n (fun y => E₁ y-W y) z v =
          (-r*s) • ∫ u in Icc (0:ℝ) 1, iteratedFDeriv ℝ n (fun y => extend (Q y) u) z v) ∧
      ∀ (out : Option Unit) (z : X) (n : ℕ), 0<n →
        let H := fun w=>∫ t,observationHessian F (extend (radius r s) t) (extend (Y z) t)
          (WithLp.toLp 2 w)/a ∂pathMeasure
        let D := coeffTensor (jet (fun y => includeBlock out (E₁ y-W y)) z n)
        let C := (a*(r*s))*(16*r)^n*h/h^n
        allSplits D C ∧ allTests D (fun _ v=>Real.sqrt (blockReference H v)) C := by
  intro F f h x W E₁
  obtain ⟨Y,Q,hY,hQ,hYE,hQE,-⟩ := actual_axis_sharp_family hk ha hr hr1 hU hsc hLip x₀ hmode
    hs hs1 hb he hSmall A hA₀ hDt
  let a₀ : NNReal := ⟨a,ha.le⟩
  have hFc : ContDiff ℝ 1 F := hU.comp (contDiff_id.const_smul (Real.sqrt a))
  have hgrad := ColdStartV13.GainFieldLipschitz.lipschitz_scaled_gradient (hU.differentiable one_ne_zero) hLip a₀
  have hZ := scaled_integrable ha (gibbs_integrable_of_mode
    (inv_pos.mpr (zero_lt_one.trans_le hk)) hsc hU.continuous x₀ hmode)
  have hf (c : ℝ) (hc : 0<c) (z : V ι) : f c z=posteriorForce F c z :=
    meanForce_eq_gradient_smoothed hFc hgrad hZ hc z
  have hFQ (y : X) (t : ℝ) : extend (Q y) t=posteriorForce F (extend (radius r s) t) (extend (Y y) t) := by
    let u := projIcc (0:ℝ) 1 zero_le_one t
    change Q y u=posteriorForce F (radius r s u) (Y y u)
    rw [hQE]
    exact hf _ ((radius_bounds hr hr1 hs hs1 u).1.trans_le (radius_bounds hr hr1 hs hs1 u).2.1) _
  have hEq (y : X) : Y y-gainAffinePath r (column s) y=
      gainOperator (gainWeight r s) (fun j=>theta j s) (tangent_integrable s) (Q y) := by
    ext1 u
    change Y y u-gainAffinePath r (column s) y u = _
    rw [axisAffine_eval,axisOperator_eval,hYE]
    have hh := actual_forward_axis_center_volterra hk ha hr hU hsc hLip x₀ hmode hs hs1 hb he
      A hA₀ hDt (x y) (W y) (u:ℝ) u.2
    refine hh.trans ?_
    congr 1
    apply setIntegral_congr_fun measurableSet_Icc
    intro z hz
    have hz' : z∈Icc (0:ℝ) 1 := ⟨hz.1,hz.2.trans u.2.2⟩
    let t : UnitInterval := projIcc (0:ℝ) 1 zero_le_one z
    have ht : (t:ℝ)=z := congrArg Subtype.val (projIcc_of_mem zero_le_one hz')
    change f (r*Real.sqrt (1-(s*z)^2)) (x y+(r*s*z) • A (s*z) 0 (x y) (W y)) = Q y t
    rw [hQE,hYE]
    change _=f (r*Real.sqrt (1-(s*(t:ℝ))^2))
      (x y+(r*s*(t:ℝ)) • A (s*(t:ℝ)) 0 (x y) (W y))
    rw [ht]
  have hVal (y u) : Q y u=f (radius r s u)
      (x y+(r*s*(u:ℝ)) • A (s*(u:ℝ)) 0 (x y) (W y)) := by rw [hQE,hYE]
  have hEnd (y : X) : E₁ y-W y=(-r*s) • ∫ u in Icc (0:ℝ) 1, extend (Q y) u := by
    let A₁ := fun u : ℝ => A (s*u) 0 (x y) (W y)
    let C₁ := extend (Q y)
    have hA (u : ℝ) (hu : u∈Icc 0 1) : HasDerivAt A₁ ((-(r*s)) • C₁ u) u := by
      have hu₀ : 0≤s*u := mul_nonneg hs.le hu.1
      have hu₁ : s*u≤s := mul_le_of_le_one_right hs.le hu.2
      have hd := hDt (s*u) ⟨by linarith [hs.trans hb],hu₁.trans_lt hb⟩ 0
        (show |(0:ℝ)|≤e by simpa using he.le) (x y) (W y)
      have hScale : HasDerivAt (fun v : ℝ => s*v) s u := by
        simpa using (hasDerivAt_id u).const_mul s
      have h := hd.scomp u hScale
      let v : UnitInterval := projIcc 0 1 zero_le_one u
      have hv : (v:ℝ)=u := congrArg Subtype.val (projIcc_of_mem zero_le_one hu)
      have hCv : C₁ u=f (r*Real.sqrt (1-(s*u)^2)) (x y+(r*(s*u)) • A₁ u) := by
        change Q y v = _
        rw [hVal]
        change f (r*Real.sqrt (1-(s*(v:ℝ))^2)) (x y+(r*s*(v:ℝ)) • A (s*(v:ℝ)) 0 (x y) (W y)) = _
        rw [hv]
        simp only [A₁,mul_assoc]
      simpa only [A₁,F,f,Function.comp_def,zero_pow (by norm_num : (2:ℕ) ≠ 0),sub_zero,
        ← hCv,smul_smul,mul_neg,mul_comm s r] using h
    have h0 : A₁ 0=W y := by simp [A₁,hA₀]
    have ht := rescaled_axis_observation A₁ C₁ (W y) h0 (r:=r*s) (c:=1) zero_lt_one
      hA C₁.continuous.continuousOn 1 (by norm_num)
    simpa only [A₁,C₁,E₁,mul_one,one_mul,neg_mul] using ht
  refine ⟨Y,Q,hY,hQ,hYE,hQE,iteratedFDeriv_axis_end E₁ W Q hQ r s hEnd,fun out z n hn=>?_⟩
  have hh := axis_center_hessian_budget hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1 hSmall
    Y Q hY hQ hEq hFQ out z hn
  apply terminal_axis_anisotropic_of_center Y hY E₁ hr hs (fun y=>?_) z n out _ hh
  convert hYE y (⟨1,by norm_num⟩ : UnitInterval) using 1
  simp [E₁,x,W]

end
end ColdStartV13.GainAxisTerminalAnisotropic

#print axioms ColdStartV13.GainAxisTerminalAnisotropic.actual_terminal_axis_anisotropic
