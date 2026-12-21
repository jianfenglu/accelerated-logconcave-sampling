import ColdStartV13.VisitGaussianClockRMS
import ColdStartV13.VisitGaussianActualSpareRead
import ColdStartV13.VisitGaussianFitNumericSupport
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.Analysis.Calculus.Deriv.Prod

open Set MeasureTheory
open scoped ContDiff
open ColdStartV13.GaussianSobolev ColdStartV13.GaussianSobolevGrowth
open ColdStartV13.GibbsCurvature ColdStartV13.RegSpaceForceIdentity ColdStartV13.ForceMixing
open ColdStartV13.GainFieldLipschitz ColdStartV13.ImplicitRowVolterra
open ColdStartV13.V13GainPhysicalRows ColdStartV13.V13OrderedGainGeometry ColdStartV13.SignedAngularSource
open ColdStartV13.ImplicitRowBlockLift ColdStartV13.VisitGaussianFixedCenter
open ColdStartV13.VisitGaussianClockKernel ColdStartV13.VisitGaussianClockData
open ColdStartV13.VisitGaussianPhysicalInverse ColdStartV13.VisitGaussianNoiseCut
open ColdStartV13.VisitGaussianClockForce ColdStartV13.VisitGaussianClockLie
open ColdStartV13.VisitGaussianClockRMS ColdStartV13.VisitGaussianClockPowers ColdStartV13.VisitGaussianAdmissible
open ColdStartV13.VisitGaussianActualSpareRead ColdStartV13.VisitGaussianLocalNumeric

namespace ColdStartV13.VisitGaussianFixedOrbitVectorOrder
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E"=>V ι
local notation "W"=>V (Bool×ι)
local notation "X"=>V (Option Bool×ι)
local notation "Path"=>C(UnitInterval,E)
local notation "I"=>Icc (0:ℝ) 1

omit [DecidableEq ι] in
theorem coordinate (f:ℝ→E)
    (h:∀n:ℕ,∀t∈I,∀i:ι,DifferentiableWithinAt ℝ
      (iteratedDerivWithin n (fun w=>f w i) I) I t)
    (n:ℕ) (u:ℝ) (hu:u∈I) (i:ι):
    iteratedDerivWithin n f I u i=iteratedDerivWithin n (fun t=>f t i) I u:=by
  let e:=PiLp.continuousLinearEquiv 2 ℝ (fun _:ι=>ℝ)
  let J:=fun (k:ℕ)(t:ℝ)(j:ι)=>iteratedDerivWithin k (fun w=>f w j) I t
  change iteratedDerivWithin n f I u i=J n u i
  induction n generalizing u i with
  | zero=>rfl
  | succ n ih=>
    have hJ:HasDerivWithinAt (J n) (J (n+1) u) I u:=by
      apply hasDerivWithinAt_pi.mpr
      intro j
      change HasDerivWithinAt (iteratedDerivWithin n (fun t=>f t j) I)
        (iteratedDerivWithin (n+1) (fun t=>f t j) I u) I u
      rw [iteratedDerivWithin_succ]
      exact (h n u hu j).hasDerivWithinAt
    have hE:∀t∈I,iteratedDerivWithin n f I t=e.symm (J n t):=by
      intro t ht
      apply PiLp.ext
      intro j
      exact ih t ht j
    have hF:HasDerivWithinAt (fun t=>e.symm (J n t)) (e.symm (J (n+1) u)) I u:=
      e.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt u hJ
    have hD:HasDerivWithinAt (iteratedDerivWithin n f I) (e.symm (J (n+1) u)) I u:=
      hF.congr_of_mem hE hu
    rw [iteratedDerivWithin_succ]
    exact congrArg (fun w:E=>w i) (hD.derivWithin (uniqueDiffOn_Icc zero_lt_one u hu))

theorem scalar_orbit_differentiable (ρ:ℝ) (K:ColdStartV13.VisitGaussianClockPowers.Matrix (Bool×ι)) (hK:∀i j,Good (K i j))
    (hs:∀i j w,K i j w= -K j i w)
    (f:W→ℝ) (hf:ContDiff ℝ ∞ f) (hg:∀i,Good (grad ρ f i))
    (P:ℝ→W) (hP:∀u∈I,HasDerivWithinAt P (vel ρ K (P u)) I u)
    (k:ℕ) (u:ℝ) (hu:u∈I):
    DifferentiableWithinAt ℝ (iteratedDerivWithin k (fun t=>f (P t)) I) I u:=by
  cases k with
  | zero=>
    rw [iteratedDerivWithin_zero]
    exact ((hf.differentiable (by simp) (P u)).hasFDerivAt.comp_hasDerivWithinAt u
      (hP u hu)).differentiableWithinAt
  | succ k=>
    let g:=powers ρ K (grad ρ f) k
    have hg':Good g:=powers_good ρ K hK _ hg k
    have hD:=((hg'.smooth.differentiable (by simp) (P u)).hasFDerivAt.comp_hasDerivWithinAt u (hP u hu))
    exact (hD.congr_of_mem (fun t ht=>orbit ρ K hK hs f hf hg P hP k t ht) hu).differentiableWithinAt

set_option maxRecDepth 2500 in
set_option maxHeartbeats 1600000 in
/-- The whole vector at physical clock order L on a single fixed original orbit.
An ODE/preservation receipt specifies that orbit once, before the output
coordinate is chosen. There is no mixed time derivative hypothesis. -/
theorem actual {U:E→ℝ} {κ a r s t θ:ℝ}
    (hk:1≤κ) (ha:0<a) (hr:0<r) (hr1:r≤1) (hU:ContDiff ℝ 1 U)
    (hsc:StrongConvexOn univ κ⁻¹ U)
    (hLip:∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀:E) (hmode:∀x,U x₀≤U x)
    (hs:0<s) (hs1:s<1) (hSmall:a*(r*s)^2≤1/8)
    (S:(E×E)→ℝ→E) (hS:∀p,S p 0=p.2 ∧ ∀v∈Icc 0 s,HasDerivWithinAt (S p)
      (-r • meanForce (gibbs (scaledPotential U a)) (scaledPotential U a)
        (r*Real.sqrt (1-v^2)) (p.1+(r*v) • S p v)) (Icc 0 s) v)
    (x:E) (φ:E≃E) (hφ:∀w,φ w=S (x,w) s) (δ:ℝ) (ha1:a≤1)
    (grade:|δ| * a*r≤(Real.sqrt (1-s^2)/2)^2)
    (hsm:a*3≤1/8) (hd:t^2+θ^2<1) (Y Q:X→Path)
    (hY:∀p,Y p=affine r t θ p+orderedOp r t θ (Q p))
    (hQ:∀p u,Q p u=posteriorForce (scaledPotential U a) (width r t θ u) (Y p u))
    (xgain:E) (L:ℕ) (hL:0<L) (hradii:Real.sqrt (1-s^2)/2≤Real.sqrt (1-t^2-θ^2))
    (Ψ:ℝ→W→W)
    (hsk:let K:=restricted (entries (clockMatrix S x s δ φ)) x twoCoordinates twoCoordinates
      ∀i j z,K i j z= -K j i z)
    (hflow:let ρ:=Real.sqrt (1-s^2)/2
      let K:=restricted (entries (clockMatrix S x s δ φ)) x twoCoordinates twoCoordinates
      ∀u∈I,∀z,HasDerivWithinAt (fun v=>Ψ v z) (vel ρ K (Ψ u z)) I u)
    (hpres:∀u∈I,MeasurePreserving (Ψ u) (gaussian (Bool×ι)) (gaussian (Bool×ι)))
    (u:ℝ) (hu:u∈I):
    let ρ:=Real.sqrt (1-s^2)/2
    let Λ:ℝ:=2^20*((L:ℝ)+1)^3
    let A:ℝ:=(ρ*a*r)^2*(2*(128*(2*(L:ℝ)+1)))^2
    let D:=fun z:W=>iteratedDerivWithin L (fun v=>Q (includeBlock none xgain+twoBlocks (Ψ v z)) ⟨1,by norm_num⟩) I u
    MemLp D 2 (gaussian (Bool×ι)) ∧
      (∫z,‖D z‖^2 ∂gaussian (Bool×ι))≤
        (Fintype.card ι:ℝ)*((16*Λ^4*192^2)^(L-1)*(16*Λ^2*192^2*A)):=by
  intro ρ Λ A D
  let N:=2*L-1
  let n:=L-1
  let K:=restricted (entries (clockMatrix S x s δ φ)) x twoCoordinates twoCoordinates
  let F:=fun (v:ℝ) (z:W)=>Q (includeBlock none xgain+twoBlocks (Ψ v z)) ⟨1,by norm_num⟩
  have hρp:0<1-s^2:=by nlinarith only [mul_pos (sub_pos.mpr hs1) (show 0<1+s by linarith)]
  have hρ:0<ρ:=by dsimp only [ρ]; positivity
  have hρ1:ρ≤1:=by
    have hh:Real.sqrt (1-s^2)≤1:=Real.sqrt_le_one.mpr (by linarith only [sq_nonneg s])
    dsimp only [ρ]
    linarith
  obtain ⟨hΛ,hΛN,hΛK,hΛB,_,_,_⟩:=clock_ceiling (L:=L) (by omega) hρ.le hρ1 ha.le ha1 hr.le hr1
  have hNL:N≤2*L:=Nat.sub_le _ _
  have hn:2*n+1≤N:=by dsimp [n,N];omega
  have hnL:n+1=L:=by dsimp [n];omega
  have hK:=noise_K hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1 hSmall S hS x φ hφ N δ ha1 grade
    Λ (zero_lt_one.trans_le hΛ) hΛK
  have hread (i:ι)(w:W):
      read Q none 1 xgain (none,i) w=
        (Q (includeBlock none xgain+twoBlocks w) ⟨1,by norm_num⟩) i:=by
    change includeBlock (none:Option Bool) (extend (Q (includeBlock none xgain+twoBlocks w)) 1)
      (none,i)=_
    simp only [includeBlock_apply,ite_true]
    have he:projIcc (0:ℝ) 1 zero_le_one 1=⟨1,by norm_num⟩:=projIcc_of_mem _ (by norm_num)
    change Q (includeBlock none xgain+twoBlocks w) (projIcc 0 1 zero_le_one 1) i=_
    rw [he]
  have hDiff(i:ι)(z:W)(k:ℕ)(v:ℝ)(hv:v∈I):
      DifferentiableWithinAt ℝ (iteratedDerivWithin k (fun w=>F w z i) I) I v:=by
    have hB:=read_data hk ha hr hr1 hsm hU hsc hLip x₀ hmode hd Y Q hY hQ none 1 xgain L N
      Λ ρ (zero_lt_one.trans_le hΛ) hρ hradii hNL hΛB (none,i)
    have H:=scalar_orbit_differentiable ρ K hK.1 hsk (read Q none 1 xgain (none,i)) hB.1 hB.2.1
      (fun w=>Ψ w z) (fun w hw=>hflow w hw z) k v hv
    have he:(fun w=>read Q none 1 xgain (none,i) (Ψ w z))=fun w=>F w z i:=
      funext fun w=>hread i (Ψ w z)
    rwa [he] at H
  have hEvery(i:ι):MemLp (fun z:W=>D z i) 2 (gaussian (Bool×ι)) ∧
      (∫ z,(D z i)^2 ∂gaussian (Bool×ι))≤(16*Λ^4*192^2)^n*(16*Λ^2*192^2*A):=by
    have H:=rms hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1 hSmall S hS x φ hφ N δ ha1 grade
      hsm hd Y Q hY hQ xgain none 1 (none,i) L n Λ hΛ hΛN hn hNL hΛK hΛB hradii Ψ hsk hflow hpres u hu
    have he:(fun z:W=>iteratedDerivWithin (n+1) (fun v=>read Q none 1 xgain (none,i) (Ψ v z)) I u)=
        fun z:W=>D z i:=by
      funext z
      rw [hnL,show (fun v=>read Q none 1 xgain (none,i) (Ψ v z))=fun v=>F v z i
        from funext fun v=>hread i (Ψ v z)]
      exact (coordinate (fun v=>F v z) (fun k v hv j=>hDiff j z k v hv) L u hu i).symm
    have hm:MemLp (fun z:W=>D z i) 2 (gaussian (Bool×ι)):=he ▸ H.1
    refine ⟨hm,?_⟩
    calc
      _ = ∫z,(iteratedDerivWithin (n+1) (fun v=>read Q none 1 xgain (none,i) (Ψ v z)) I u)^2
          ∂gaussian (Bool×ι) := integral_congr_ae (Filter.Eventually.of_forall
            (fun z=>congrArg (fun v:ℝ=>v^2) (congrFun he z).symm))
      _ ≤ _ := H.2
  exact ⟨memLp_piLp_iff.mpr (fun i=>(hEvery i).1),
    vector_price (gaussian (Bool×ι)) D _ hEvery⟩

end
end ColdStartV13.VisitGaussianFixedOrbitVectorOrder
#print axioms ColdStartV13.VisitGaussianFixedOrbitVectorOrder.coordinate
#print axioms ColdStartV13.VisitGaussianFixedOrbitVectorOrder.actual
