import ColdStartV13.VisitGaussianInitialGeometryCut
import ColdStartV13.VisitGaussianActualOriginalMoment
import ColdStartV13.VisitGaussianLiteralAngularMoment
import ColdStartV13.VisitGaussianFitGaussianPull
import ColdStartV13.VisitGaussianFitNumericSupport
import ColdStartV13.VisitGaussianTerminalPackedMoment
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ContDiff
open ColdStartV13.ImplicitRowVolterra ColdStartV13.V13OrderedGainGeometry
open ColdStartV13.RegSpaceForceIdentity ColdStartV13.SignedAngularSource
open ColdStartV13.GaussianSobolev ColdStartV13.SignedAngularOrderedLift ColdStartV13.SignedAngularVelocityGaussian
namespace ColdStartV13.VisitGaussianInitialFromMoment
open Set Finset MeasureTheory ProbabilityTheory
open ColdStartV13.Precision ColdStartV13.VisitValidity ColdStartV13.VisitScales
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.ComparisonTableBounds
open ColdStartV13.GaussianSobolev ColdStartV13.VisitGrid ColdStartV13.QuadratureTensor
open ColdStartV13.VisitInitialLieForce ColdStartV13.VisitInitialMarkedReadWeights
open ColdStartV13.VisitGaussianInitialMismatch ColdStartV13.VisitGaussianInitialSignedDonor
open ColdStartV13.VisitGaussianInitialGeometryCut ColdStartV13.VisitGaussianLiteralAngularMoment
open ColdStartV13.SignedAngularChart ColdStartV13.SignedAngularActiveCommutator ColdStartV13.SignedAngularTwoLeg
open ColdStartV13.VisitGaussianLocalNumeric ColdStartV13.VisitGaussianCanonicalAngularPull ColdStartV13.VisitGaussianNativePower
open ColdStartV13.GibbsCurvature ColdStartV13.GainFieldLipschitz ColdStartV13.ForceMixing
noncomputable section
variable {d:ℕ}
local notation "E" => V (Fin d)
local notation "X" => ColdStartV13.V13GainPhysicalRows.GainInput (J:=Bool) (ι:=Fin d)
local notation "Path" => C(UnitInterval,E)

/-- Actual initial B and dB on the original single root path, with no supplied moment budget. -/
theorem actual {A₀ K s B:ℕ} (hHuge:6602≤A₀) (hPow:2*(B+3)+1≤A₀) (hK:16≤K)
    (hdy:K=2^s) (hCut:A₀^2≤K) (hDim:(d:ℝ)≤(2:ℝ)^(bits A₀ K s))
    {U:E→ℝ} {κ:ℝ} (hk:1≤κ) (hU:ContDiff ℝ 1 U)
    (hsc:StrongConvexOn univ κ⁻¹ U) (hLip:∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀:E) (hmode:∀x,U x₀≤U x) (x:E):
    let a:=Precision.a A₀ K
    let L:=bits A₀ K s
    let p:=s*A₀
    let m:ℕ:=2^p
    let k:ℕ:=(L-7)+2
    let _budget:ℝ:=((m-1:ℕ):ℝ)^k/3
    let F:=posteriorFrame (by omega:90≤A₀) hK hdy hCut hk hsc hU hLip x₀ hmode
    let f:=meanForce (gibbs (scaledPotential U a)) (scaledPotential U a)
    ∃Y Q:ℝ×X→Path,(∀v∈unit,∀b:X,Y (1/2-v,b)=affine 1 0 (v/2) b+orderedOp 1 0 (v/2) (Q (1/2-v,b)) ∧
      ∀u,Q (1/2-v,b) u=posteriorForce (scaledPotential U a) (width 1 0 (v/2) u) (Y (1/2-v,b) u)) ∧
    ∃ A:ℝ→E→E,(∀z,A 0 z=z) ∧ (∀v∈unit,∀z,HasDerivAt (fun s=>A s z) ((-1/2:ℝ) • raw f x (v,A v z)) v) ∧
    ∀v∈unit,∀b:Bool,
      let S:=fun (t:ℝ) z=>A (2*t) z
      let err:=fun z=>readout F (v/2) x b z-(if b then deriv (fun t=>S t z) (v/2) else S (v/2) z)
      MemLp err 2 (stdGaussian E) ∧ (∫z,‖err z‖^2 ∂stdGaussian E)≤(ε₀ A₀ K)^B:=by
  intro a L p m k budget F f
  have moment:OriginalMoment (Fin d):=VisitGaussianActualOriginalMoment.actual (Fin d)
  have hA:90≤A₀:=by omega
  have ha:0<a:=a_pos (by omega)
  obtain ⟨hp,hq,hQ,_⟩:=scheduled_row_inputs hA hK hdy hCut
  have hsm:a*3≤1/8:=by
    have e:a≤(1/2:ℝ)^5:=(pow_le_pow_of_le_one hq.le (by linarith only [hQ]) (show 5≤A₀ by omega)).trans (pow_le_pow_left₀ hq.le hQ _)
    norm_num at e;linarith
  have hL:14≤L:=by
    change 14≤K^2*(s*A₀)
    exact (by nlinarith :14≤K^2).trans (Nat.le_mul_of_pos_right _ hp)
  have hM:m=K^A₀:=(M₀_dyadic hdy).symm
  have hm:2≤m:=by rw [hM];exact (by omega:2≤K).trans (Nat.le_self_pow (by omega) _)
  have hScale:(2:ℝ)^(2*(B+3))≤((m-1:ℕ):ℝ):=by
    have he:(2:ℕ)^(2*(B+3)+1)≤m:=by rw [hM];exact (Nat.pow_le_pow_right (by decide) hPow).trans (Nat.pow_le_pow_left (by omega) _)
    rw [pow_succ] at he
    have hn:(0:ℕ)<2^(2*(B+3)):=by positivity
    have hpow:(2:ℕ)^(2*(B+3))≤m-1:=by omega
    exact_mod_cast hpow
  have hf:2*(k+4)≤m:=by
    have hLK:L≤K^3:=bits_le hK hdy hCut
    have hkL:k+4≤L:=by dsimp [k];omega
    rw [hM]
    calc _≤2*K^3:=Nat.mul_le_mul_left _ (hkL.trans hLK)
         _≤K^3*K:=by rw [mul_comm 2];gcongr;omega
         _=K^4:=by ring
         _≤_:=Nat.pow_le_pow_right (by omega) (by omega)
  obtain ⟨Y,Q,hQ,hPhys,hEq,hSection⟩:=
    VisitGaussianInitialGeometryCut.actual hk ha hsm hU hsc hLip x₀ hmode
  have hBudget:(d:ℝ)*(G L)^(66*L)≤budget:=by
    have e:k=L-5:=by dsimp [k];omega
    simpa only [budget,e,G] using VisitGaussianNativePower.initial hK hL (bits_le hK hdy hCut) hHuge hM hDim
  have htest(n)(hn:n=k+4 ∨ n=k+5)(i:Fin d)(v)(hv:v∈unit):
      let T:=fun z:E×E=>iteratedDeriv n (fun t=>Q (t,packed x z.1 z.2) ⟨1,by norm_num⟩) (1/2-v) i
      MemLp T 2 ((stdGaussian E).prod (stdGaussian E)) ∧
      (∫z,(T z)^2 ∂((stdGaussian E).prod (stdGaussian E)))≤budget:=by
    have hn':0<n:=by dsimp [k] at hn;omega
    have hnL:n≤L:=by dsimp [k] at hn;omega
    obtain ⟨hDisk,hTan⟩:=initial_window hv
    have H:=VisitGaussianTerminalPackedMoment.coordinate moment hk ha (by norm_num:0<(1:ℝ)) (by norm_num)
      hsm hU hsc hLip x₀ hmode hDisk (by norm_num:|(1/2:ℝ)|≤1) hTan Y Q hQ hPhys x L n hn' hnL i
    exact ⟨H.1,H.2.trans (by simpa only [Fintype.card_fin] using hBudget)⟩
  have hF:(∀η,F.force η=f η) ∧ (F.lip:ℝ)=a ∧ (F.rootBound:ℝ)=rowBound p (Precision.q A₀ K):=by
    unfold F posteriorFrame scheduledFrame
    generalize scheduled_row_inputs hA hK hdy hCut = hD
    rcases hD with ⟨_,_,_,_,_,_,_⟩
    exact ⟨fun _=>rfl,rfl,rfl⟩
  obtain ⟨A,h₀,hD,hR⟩:=VisitGaussianRootSolved.price hk ha hU hsc hLip x₀ hmode x F hp (fun η _ _=>hF.1 η)
  refine ⟨Y,Q,hEq,A,h₀,hD,?_⟩
  intro v hv b S err
  have hcut(n:ℕ)(hn:n=k+4 ∨ n=k+5):∀i:Fin d,∀t∈unit,
      MemLp (fun z=>jet f x n (t,A t z) i) 2 (stdGaussian E) ∧
      (∫z,(jet f x n (t,A t z) i)^2 ∂stdGaussian E)≤budget:=by
    intro i t ht
    exact cost hk ha hU hsc hLip x₀ hmode x A h₀ hD Y Q hEq n t ht i budget
      (fun z=>hSection n t ht (packed x z.1 z.2) ⟨1,by norm_num⟩)
      (htest n hn i t ht).1 (htest n hn i t ht).2
  obtain ⟨he1,he₂⟩:=hR k hf budget budget (hcut _ (Or.inl rfl)) (hcut _ (Or.inr (by omega))) v hv b
  refine ⟨he1,he₂.trans ?_⟩
  rw [Fintype.card_fin,ε₀_dyadic hK hdy]
  let D:=(1+8*(m:ℝ)^2)*(2/((m-1:ℕ):ℝ)^(k+1))
  have hD0:0≤D:=by dsimp [D];positivity
  let W:=∑j,|weights p (v/2) b j|
  have hW:W≤rowBound p (Precision.q A₀ K):=weights_row hp hq (by linarith) ⟨by linarith only [hv.1],by linarith only [hv.2]⟩ b
  have hc:=VisitGaussianInitialFejerPrecision.amplification hD0 ha.le hW (VisitGaussianInitialFejerPrecision.contraction hA hK hdy hCut)
  let H:=D+W*(a*((D/4)/(1-a*rowBound p (Precision.q A₀ K))))
  rw [hF.2.1,hF.2.2]
  change H^2*((d:ℝ)*(2*budget+budget))≤_
  have ht:0<1-a*rowBound p (Precision.q A₀ K):=by linarith only [VisitGaussianInitialFejerPrecision.contraction hA hK hdy hCut]
  have hH:0≤H:=by dsimp [H,W];positivity
  apply VisitGaussianInitialFejerPrecision.finite (j:=L-7) hm (by omega) (by omega) hDim (by dsimp [budget];positivity) hH _ hScale hc
  change 2*(((m-1:ℕ):ℝ)^k/3)+((m-1:ℕ):ℝ)^k/3≤_
  dsimp only [k];linarith
end
end ColdStartV13.VisitGaussianInitialFromMoment
#print axioms ColdStartV13.VisitGaussianInitialFromMoment.actual

