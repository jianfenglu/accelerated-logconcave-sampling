import ColdStartV13.V13SignedAngularAdjointRegularity
import ColdStartV13.V13SignedAngularScheduleScale
open Set Filter MeasureTheory
open scoped Topology
open ColdStartV13.GaussianSobolev ColdStartV13.ImplicitRowVolterra
open ColdStartV13.V13OrderedGainGeometry ColdStartV13.SignedAngularSource
open ColdStartV13.SignedAngularOrderedLift ColdStartV13.SignedAngularAdjointRegularity
open ColdStartV13.SignedAngularChart
namespace ColdStartV13.SignedAngularPrefixVelocity
noncomputable section
variable {ι:Type} [Fintype ι]
local notation "E" => V ι
local notation "Path" => C(UnitInterval,E)

def legRead (s:UnitInterval) (j:Bool):Path→L[ℝ]E:=
  (ContinuousMap.evalCLM ℝ s).comp (prefixCLM (slope 1 1 j) (slope_integrable 1 1 j))

/-- Genuine angular derivative before the fixed-time calibration.
The first angular derivative of the signed vertical multiplier is
the explicit scalar minus ψ, including both sides of the join. -/
theorem observation_angular (r t ψ:ℝ) (w g:E) (Q:ℝ→Path) (z:ℝ)
    (hQ:DifferentiableAt ℝ Q z) (s:UnitInterval) :
    HasDerivAt (fun θ=>obs r t (signedAngle ψ θ) w g (Q θ) s)
      (-(r • (t • legRead s false (deriv Q z),
        signedAngle ψ z • legRead s true (deriv Q z) + (-ψ) • legRead s true (Q z)))) z := by
  have hh:HasDerivAt (signedAngle ψ) (-ψ) z:=by
    have hh := (hasDerivAt_const z (1/2:ℝ)).sub (hasDerivAt_id z)
    change HasDerivAt (fun u:ℝ=>ψ*(1/2-u)) (-ψ) z
    simpa only [Pi.sub_apply,id_eq,zero_sub,mul_neg,mul_one] using hh.const_mul ψ
  have h(j:Bool):HasDerivAt (fun θ=>legRead s j (Q θ)) (legRead s j (deriv Q z)) z:=by
    have hR:HasFDerivAt (legRead s j) (legRead s j) (Q z):=ContinuousLinearMap.hasFDerivAt (legRead (ι:=ι) s j) (x:=Q z)
    exact HasFDerivAt.comp_hasDerivAt z hR hQ.hasDerivAt
  have hf := (hasDerivAt_const z w).sub (((h false).const_smul t).const_smul r)
  have hs := (hasDerivAt_const z g).sub ((hh.smul (h true)).const_smul r)
  have hX := hf.prodMk hs
  have he : (fun θ=>obs r t (signedAngle ψ θ) w g (Q θ) s)=
      (fun θ=>(w-r • (t • legRead s false (Q θ)),g-r • (signedAngle ψ θ • legRead s true (Q θ)))):=by
    funext θ
    simp only [obs,prefix_factor t (signedAngle ψ θ),Bool.false_eq_true,ite_false,ite_true,legRead]
    rfl
  rw [he]
  convert hX using 1
  simp only [zero_sub,Prod.smul_mk,Prod.neg_mk]

/-- For a fixed continuous force path, the linear source integral
carries exactly the path-time derivative on either leg. The shared
corner has the correct one-sided derivative on each side. -/
theorem per_leg_read (Q:Path) (u:ℝ) :
    let clamp:=projIcc (0:ℝ) 1 zero_le_one
    (u∈Set.Icc (0:ℝ) (1/2) →
      HasDerivWithinAt (fun s=>legRead (clamp s) false Q) 0 (Set.Icc 0 (1/2)) u ∧
      HasDerivWithinAt (fun s=>legRead (clamp s) true Q) ((2:ℝ) • extend Q u) (Set.Icc 0 (1/2)) u) ∧
    (u∈Set.Icc (1/2:ℝ) 1 →
      HasDerivWithinAt (fun s=>legRead (clamp s) false Q) ((2:ℝ) • extend Q u) (Set.Icc (1/2) 1) u ∧
      HasDerivWithinAt (fun s=>legRead (clamp s) true Q) 0 (Set.Icc (1/2) 1) u) := by
  intro clamp
  have hRead(v:ℝ):
      obs 1 1 1 (0:E) 0 Q (clamp v)=(-legRead (clamp v) false Q,-legRead (clamp v) true Q) := by
    simp only [obs,one_smul,zero_sub,legRead]
    rfl
  have hV(v:ℝ)(hv:v∈Set.Icc (0:ℝ) (1/2)):
      legRead (clamp v) false Q=0 ∧ legRead (clamp v) true Q=(2:ℝ) • ∫ t in (0:ℝ)..v,extend Q t := by
    let p:UnitInterval:=⟨v,⟨hv.1,hv.2.trans (by norm_num)⟩⟩
    have hp:clamp v=p:=projIcc_of_mem zero_le_one p.2
    have h:=hRead v
    rw [hp,obs_vertical 1 1 1 (0:E) 0 Q p hv.2] at h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    dsimp only at h₁ h₂
    simp only [one_mul,mul_one,zero_sub] at h₁ h₂
    rw [hp]
    exact ⟨neg_eq_zero.mp h₁.symm,neg_injective h₂.symm⟩
  have hH(v:ℝ)(hv:v∈Set.Icc (1/2:ℝ) 1):
      legRead (clamp v) false Q=(2:ℝ) • ∫ t in (1/2:ℝ)..v,extend Q t ∧
      legRead (clamp v) true Q=(2:ℝ) • ∫ t in (0:ℝ)..(1/2:ℝ),extend Q t := by
    let p:UnitInterval:=⟨v,⟨(by norm_num:(0:ℝ)≤1/2).trans hv.1,hv.2⟩⟩
    have hp:clamp v=p:=projIcc_of_mem zero_le_one p.2
    have h:=hRead v
    rw [hp,obs_horizontal 1 1 1 (0:E) 0 Q p hv.1] at h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    dsimp only at h₁ h₂
    simp only [one_mul,mul_one,zero_sub] at h₁ h₂
    rw [hp]
    exact ⟨neg_injective h₁.symm,neg_injective h₂.symm⟩
  have hFTC (b:ℝ) : HasDerivAt (fun v=>∫t in b..v,extend Q t) (extend Q u) u :=
    intervalIntegral.integral_hasDerivAt_right ((extend Q).continuous.intervalIntegrable _ _)
      ((extend Q).continuous.stronglyMeasurable.stronglyMeasurableAtFilter)
      (extend Q).continuous.continuousAt
  constructor
  · intro hu
    exact ⟨(hasDerivWithinAt_const u _ (0:E)).congr (fun v hv=>(hV v hv).1) (hV u hu).1,
      ((hFTC 0).const_smul (2:ℝ)).hasDerivWithinAt.congr (fun v hv=>(hV v hv).2) (hV u hu).2⟩
  · intro hu
    exact ⟨((hFTC (1/2)).const_smul (2:ℝ)).hasDerivWithinAt.congr (fun v hv=>(hH v hv).1) (hH u hu).1,
      (hasDerivWithinAt_const u _ ((2:ℝ) • ∫ t in (0:ℝ)..(1/2:ℝ),extend Q t)).congr
        (fun v hv=>(hH v hv).2) (hH u hu).2⟩

/-- The mixed derivative of the actual observed-prefix angle mark:
the two leg derivatives are obtained from exact line integrals,
not by differentiating a pointwise width surrogate. -/
theorem path_velocity_of_angular (r t ψ:ℝ) (w g:E) (Q:ℝ→Path) (z u:ℝ)
    (hQ:DifferentiableAt ℝ Q z) :
    let O:=fun u=>deriv (fun θ=>obs r t (signedAngle ψ θ) w g (Q θ) (projIcc (0:ℝ) 1 zero_le_one u)) z
    let q:=extend (Q z) u
    let dq:=extend (deriv Q z) u
    (u∈Set.Icc (0:ℝ) (1/2) →
       HasDerivWithinAt O (-(r • (0,(2*signedAngle ψ z) • dq + (-2*ψ) • q))) (Set.Icc 0 (1/2)) u) ∧
    (u∈Set.Icc (1/2:ℝ) 1 →
       HasDerivWithinAt O (-(r • ((2*t) • dq,0))) (Set.Icc (1/2) 1) u) :=by
  intro O q dq
  let κ:=projIcc (0:ℝ) 1 zero_le_one
  have ho : O = fun s=>-(r • (t • legRead (κ s) false (deriv Q z),
    signedAngle ψ z • legRead (κ s) true (deriv Q z) + (-ψ) • legRead (κ s) true (Q z))) :=
    funext fun s=>(observation_angular r t ψ w g Q z hQ (κ s)).deriv
  constructor
  · intro hu
    rw [ho]
    obtain ⟨h₁,h₂⟩:=(per_leg_read (deriv Q z) u).1 hu
    have h₃:=((per_leg_read (Q z) u).1 hu).2
    have hh:= ((h₁.const_smul t).prodMk
      ((h₂.const_smul (signedAngle ψ z)).add (h₃.const_smul (-ψ)))).const_smul (-r)
    convert hh using 1
    · funext s
      simp only [Pi.smul_apply,Pi.add_apply,Pi.neg_apply,neg_smul,κ]
    · simp only [neg_smul,smul_zero,smul_smul,mul_comm,mul_neg,neg_mul,q,dq]
  · intro hu
    rw [ho]
    obtain ⟨h₁,h₂⟩:=(per_leg_read (deriv Q z) u).2 hu
    have h₃:=((per_leg_read (Q z) u).2 hu).2
    have hh:= ((h₁.const_smul t).prodMk
      ((h₂.const_smul (signedAngle ψ z)).add (h₃.const_smul (-ψ)))).const_smul (-r)
    convert hh using 1
    · funext s
      simp only [Pi.smul_apply,Pi.add_apply,Pi.neg_apply,neg_smul,κ]
    · simp only [neg_smul,smul_zero,zero_add,smul_smul,mul_comm,dq]

end
end ColdStartV13.SignedAngularPrefixVelocity
#print axioms ColdStartV13.SignedAngularPrefixVelocity.observation_angular

#print axioms ColdStartV13.SignedAngularPrefixVelocity.path_velocity_of_angular

