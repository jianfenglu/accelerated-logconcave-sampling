import ColdStartV13.GainAxisSharpFamily
import ColdStartV13.V13PhysicalForceReadout
import ColdStartV13.GainAxisFactorialBudget

/-! Pure horizontal clock: the exact same physical axis force has
uniform all-order tested spatial jets at every prefix t∈[0,s]. -/
open Set MeasureTheory
open scoped ContDiff NNReal
namespace ColdStartV13.GainAxisForceJets

noncomputable section

open ColdStartV13.GaussianSobolev ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open ColdStartV13.GainAxisSharpFamily ColdStartV13.GainAxisSharpGeometry
open ColdStartV13.GainActualForwardClock ColdStartV13.GainForwardClock
open ColdStartV13.GainAngleFlow ColdStartV13.GainSkewScalar
open ColdStartV13.V13GainPhysicalRows ColdStartV13.V13GainPhysicalSolution
open ColdStartV13.ImplicitRowVolterra ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.ImplicitRowBlockHessian ColdStartV13.RegSpaceGainAffineBudget
open ColdStartV13.ImplicitRowFiniteRecurrence ColdStartV13.ImplicitRowLeastBudget
open ColdStartV13.ImplicitRowStarCML ColdStartV13.ImplicitRowTaylor
open ColdStartV13.ImplicitRowTensorSlots ColdStartV13.ImplicitRowTestedSlots
open ColdStartV13.CumulantMajorant ColdStartV13.V13PhysicalForceReadout
open ColdStartV13.RegSpaceForceIdentity ColdStartV13.GainAxisFactorialBudget

variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "W" => V ι
local notation "X" => GainInput (J:=Unit) (ι:=ι)

set_option maxHeartbeats 2500000 in
/-- Exact actual force from any matching compact-axis solution S.
Center inputs are normalized x/r, Gaussian inputs are unscaled.
The uniform positive-width budget retains the same S at every t. -/
theorem actual_axis_force_spatial_jets {U : W→ℝ} {κ a r s : ℝ}
    (hk : 1≤κ) (ha : 0<a) (hr : 0<r) (hr1 : r≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn Set.univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : W) (hmode : ∀ x,U x₀≤U x) (hs : 0<s) (hs1 : s<1)
    (hSmall : a*(r*s)^2≤1/8)
    (S : W×W→ℝ→W)
    (hS : ∀ p,S p 0=p.2 ∧ ∀ t∈Icc 0 s,HasDerivWithinAt (S p)
      (-r • axisForce (gibbs (scaledPotential U a)) (scaledPotential U a) r p.1 t (S p t))
      (Icc 0 s) t)
    (o : Option Unit) (t : ℝ) (ht : t∈Icc 0 s) :
    let h := r*Real.sqrt (1-s^2)
    let F := scaledPotential U a
    let P := fun y : X => includeBlock o (axisForce (gibbs F) F r
      (r • projectBlock none y) t (S (r • projectBlock none y,projectBlock (some ()) y) t))
    ContDiff ℝ ω P ∧ ∀ z n,0<n →
      let C := (n.factorial:ℝ)*(a*(32*r)^n*h/h^n)
      ‖iteratedFDeriv ℝ n P z‖ ≤ C ∧
      allSplits (coeffTensor (iteratedFDeriv ℝ n P z)) C ∧
      allTests (coeffTensor (iteratedFDeriv ℝ n P z)) (fun _ v=>Real.sqrt (energy v)) C := by
  intro h F P
  let f := meanForce (gibbs F) F
  let K : ℝ≥0 := ⟨a,ha.le⟩
  let b := 2*r
  let L := (r*s)^2
  have hc := hU.differentiable one_ne_zero
  have hf : ContDiffOn ℝ 1 (Function.uncurry f) (Ioi (0:ℝ) ×ˢ (univ : Set W)) :=
    actual_meanForce_joint_smooth hk ha hU hsc hLip x₀ hmode 1
  have hK (q : ℝ) (hq : 0<q) (hqr : q≤r) : LipschitzWith K (f q) :=
    actual_meanForce_lipschitz hk ha hU hsc hLip x₀ hmode q hq (hqr.trans hr1)
  obtain ⟨e,b',he,hb',A,_,hA₀,_,_,hDt⟩ := smooth_even_angle_flow hr hs hs1 f hf K hK
  let A₀ := fun (p : W×W) (v : ℝ) => A v 0 p.1 p.2
  have hA (p : W×W) : A₀ p 0=p.2 ∧ ∀ t∈Icc 0 s, HasDerivWithinAt (A₀ p)
      (-r • f (r*Real.sqrt (1-t^2)) (p.1+(r*t) • A₀ p t)) (Icc 0 s) t := by
    refine ⟨hA₀ 0 p.1 p.2,fun v hv=>?_⟩
    have H := hDt v ⟨by linarith [hv.1,hs.trans hb'],hv.2.trans_lt hb'⟩ 0
      (show |(0:ℝ)|≤e by simpa using he.le) p.1 p.2
    simpa [A₀] using H.hasDerivWithinAt (s:=Icc 0 s)
  obtain ⟨Y,Q,hY,hQ,hYE,hQE,hB⟩ := actual_axis_sharp_family hk ha hr hr1 hU hsc hLip x₀ hmode
    hs hs1 hb' he hSmall A hA₀ hDt
  have hh : 0<h := (radius_bounds hr hr1 hs hs1 ⟨0,by norm_num⟩).1
  have hRadius (u : UnitInterval) := radius_bounds hr hr1 hs hs1 u
  let u : UnitInterval := ⟨t/s,div_nonneg ht.1 hs.le,(div_le_one hs).mpr ht.2⟩
  have hut : s*(u:ℝ)=t := by
    change s*(t/s)=t
    field_simp
  have hQread (y : X) : P y=includeBlock o (Q y u) := by
    rw [hQE,hYE]
    change includeBlock o (f (r*Real.sqrt (1-t^2))
      ((r • projectBlock none y)+(r*t) • S (r • projectBlock none y,projectBlock (some ()) y) t)) =
      includeBlock o (f (r*Real.sqrt (1-(s*(u:ℝ))^2))
        ((r • projectBlock none y)+(r*s*(u:ℝ)) • A (s*(u:ℝ)) 0
          (r • projectBlock none y) (projectBlock (some ()) y)))
    rw [mul_assoc r s (u:ℝ),hut]
    have H := axis_paths_agree S A₀ f hr hs hs1 K hK hS hA
      (r • projectBlock none y,projectBlock (some ()) y) t ht
    change S (r • projectBlock none y,projectBlock (some ()) y) t =
      A t 0 (r • projectBlock none y) (projectBlock (some ()) y) at H
    rw [H]
  have hPC : ContDiff ℝ ω P := by
    rw [funext hQread]
    let E : C(UnitInterval,W)→L[ℝ]W := ContinuousMap.evalCLM ℝ u
    change ContDiff ℝ ω (includeBlock o ∘ E ∘ Q)
    exact (includeBlock (ι:=ι) o).contDiff.comp (E.contDiff.comp hQ)
  refine ⟨hPC,fun z n hn => ?_⟩
  let η := fun v : UnitInterval=>gainAffineCoefficients r (fun j=>column s j v)
  have hη (v : UnitInterval) : energy (fun j => η v j/b)≤1 :=
    gainAffine_scaled_energy r (fun j=>column s j v) hr (columnEnergy_le_one hs hs1 v)
  have hAeq (y : X) (v : UnitInterval) :
      affineRead (η v) 0 y=gainAffinePath r (column s) y v := by
    change scalarRead (η v) y+0=gainAffinePath r (column s) y v
    rw [add_zero]
    exact (gainAffinePath_apply r (column s) y v).symm
  have hrows (k : ℕ) (hk' : 0<k) :
      a*L*(8*b)^k*h/h^k ∈ budgetSet
        (rowTensor (fun y v=>includeBlock o (Y y v))
          (fun y v=>includeBlock o (affineRead (η v) 0 y)) z k)
        (fun _ v=>Real.sqrt (energy v)) := by
    have H := hB o z k hk'
    refine ⟨by positivity,fun v=>?_⟩
    have hv : projIcc (0:ℝ) 1 zero_le_one (v:ℝ)=v := projIcc_of_mem zero_le_one v.2
    have hEq : rowTensor (fun y v=>includeBlock o (Y y v))
        (fun y v=>includeBlock o (affineRead (η v) 0 y)) z k v =
        rowTensor (fun y u=>includeBlock o (extend (Y y) u))
          (fun y u=>includeBlock o (extend (gainAffinePath r (column s) y) u)) z k (v:ℝ) := by
      unfold rowTensor
      congr 2
      funext y
      change includeBlock o (Y y v)-includeBlock o (affineRead (η v) 0 y) =
        includeBlock o (Y y (projIcc (0:ℝ) 1 zero_le_one (v:ℝ))) -
        includeBlock o (gainAffinePath r (column s) y (projIcc (0:ℝ) 1 zero_le_one (v:ℝ)))
      rw [hv,hAeq]
    rw [hEq]
    simpa only [L,b,show 8*(2*r)=16*r by ring] using H.2 (v:ℝ)
  have hPF (v : UnitInterval) : ContDiff ℝ ω (fun y=>Y y v) :=
    by
      let E : C(UnitInterval,W)→L[ℝ]W := ContinuousMap.evalCLM ℝ v
      change ContDiff ℝ ω (E ∘ Y)
      exact E.contDiff.comp hY
  have hRead := physical_posterior_force_readout o hk (a:=K) (show 0<K from ha)
    hh (show 0<b by dsimp [b]; positivity) (show 0≤L from sq_nonneg _) hSmall hsc hc hLip x₀ hmode
    (fun v=>radius r s v) (fun v=>(hRadius v).2.1) (fun v=>(hRadius v).2.2)
    (fun y v=>Y y v) hPF η (fun _=>0) hη z hrows hn
  let J : W→L[ℝ]W := Real.sqrt a • ContinuousLinearMap.id ℝ W
  have hFC : ContDiff ℝ 1 F := hU.comp J.contDiff
  have hZ : Integrable (fun v=>Real.exp (-F v)) volume :=
    scaled_integrable ha (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le hk))
      hsc hU.continuous x₀ hmode)
  have hPost (y : X) : posteriorForce F (radius r s u) (Y y u)=Q y u := by
    rw [hQE]
    symm
    exact meanForce_eq_gradient_smoothed hFC
      (ColdStartV13.GainFieldLipschitz.lipschitz_scaled_gradient hc hLip K) hZ
      (hh.trans_le (hRadius u).2.1) _
  have hT : rowTensor (fun y v=>includeBlock o (posteriorForce F (radius r s v) (Y y v)))
      (fun _ _=>0) z n u=coeffTensor (jet P z n) := by
    unfold rowTensor
    congr 2
    funext y
    change includeBlock o (posteriorForce F (radius r s u) (Y y u))-0=P y
    rw [sub_zero,hPost,hQread]
  let T := rowTensor (fun y v=>includeBlock o (posteriorForce F (radius r s v) (Y y v)))
    (fun _ _=>0) z n u
  have H : allSplits T (a*(16*b)^n*h/h^n) ∧
      allTests T (fun _ w=>Real.sqrt (energy w)) (a*(16*b)^n*h/h^n) := hRead.2 u
  change T=coeffTensor (jet P z n) at hT
  rw [hT,show 16*b=32*r by dsimp [b]; ring] at H
  exact actual_derivative_of_axis_budget P z hn (by positivity) H.1 H.2

end
end ColdStartV13.GainAxisForceJets
