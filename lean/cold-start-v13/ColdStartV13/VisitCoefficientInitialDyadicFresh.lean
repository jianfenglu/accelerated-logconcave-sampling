import ColdStartV13.VisitCoefficientInitialNativeLag
import ColdStartV13.VisitCoefficientInitialZeroDelta
import ColdStartV13.VisitCoefficientToleranceDyadic
import ColdStartV13.VisitCoefficientPhysicalDyadic
import ColdStartV13.GainForwardClock
import ColdStartV13.VisitInitialLieForce
namespace ColdStartV13.VisitCoefficientInitialDyadicFresh
open Set MeasureTheory ProbabilityTheory Real
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.ComparisonTableTree ColdStartV13.VisitShift ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.VisitCoefficientPhysicalDyadic ColdStartV13.VisitCoefficientToleranceDyadic
open ColdStartV13.VisitCoefficientInitialOmega ColdStartV13.VisitInitialOutputMarkedEnergy
open ColdStartV13.GainForwardClock ColdStartV13.GainSkewScalar ColdStartV13.GainActualForwardClock
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open ColdStartV13.VisitFreshScoreTolerance ColdStartV13.VisitFreshScoreThreshold
open scoped ENNReal NNReal
noncomputable section
variable {d:ℕ}
local notation "E" => V (Fin d)
local notation "Z" => E×E

def force (C:Data d) (x:E) (t:ℝ) (v:E):E:=
  axisForce (gibbs (scaledPotential C.U C.a)) (scaledPotential C.U C.a) 1 x t v

def InitialGenuine (C:Data d) (S:Z→ℝ→E) :Prop:=
  (∀p,S p 0=p.2) ∧ ∀p t,t∈Icc (0:ℝ) (1/2)→HasDerivAt (S p) (-force C p.1 t (S p t)) t

def Weak (C:Data d) (S:Z→ℝ→E) :Prop:=
  ∀p,S p 0=p.2 ∧ ∀t∈Icc (0:ℝ) (1/2),
    HasDerivWithinAt (S p) (-force C p.1 t (S p t)) (Icc (0:ℝ) (1/2)) t


/-- The half-speed Fejér clock returned by the native numeric theorem is the
actual scalar ODE witness used by both zero-origin marks. -/
theorem from_half_clock (C:Data d) (A:E→ℝ→E→E)
    (h₀:∀x z,A x 0 z=z)
    (hA:∀x v,v∈Icc (0:ℝ) 1→∀ z,
      HasDerivAt (fun u=>A x u z) ((-1/2:ℝ) • VisitInitialLieForce.raw
        (meanForce (gibbs (scaledPotential C.U C.a)) (scaledPotential C.U C.a)) x (v,A x v z)) v):
    InitialGenuine C (fun p t=>A p.1 (2*t) p.2) :=by
  refine ⟨fun p=>by simpa only [mul_zero] using h₀ p.1 p.2,?_⟩
  intro p t ht
  have ht':2*t∈Icc (0:ℝ) 1:=⟨by linarith only [ht.1],by linarith only [ht.2]⟩
  have hc:HasDerivAt (fun u:ℝ=>2*u) 2 t:=by simpa using (hasDerivAt_id t).const_mul (2:ℝ)
  have h:=(hA p.1 (2*t) ht' p.2).scomp t hc
  let f:=meanForce (gibbs (scaledPotential C.U C.a)) (scaledPotential C.U C.a)
  let S:=fun u=>A p.1 (2*u) p.2
  change HasDerivAt S ((2:ℝ) • ((-1/2:ℝ) • VisitInitialLieForce.raw f p.1 (2*t,S t))) t at h
  have he:force C p.1 t (S t)=VisitInitialLieForce.raw f p.1 (2*t,S t):=by
    simp [force,axisForce,VisitInitialLieForce.raw,f,show 2*t/2=t by ring]
  change HasDerivAt S (-force C p.1 t (S t)) t
  rw [he]
  convert h using 1
  module

theorem weaken (C:Data d) (S:Z→ℝ→E) (hS:InitialGenuine C S):Weak C S :=
  fun p=>⟨hS.1 p,fun t ht=>(hS.2 p t ht).hasDerivWithinAt⟩

theorem agree (C:Data d) (S T:Z→ℝ→E) (hS:Weak C S) (hT:Weak C T):
    ∀p t,t∈Icc (0:ℝ) (1/2)→S p t=T p t:=by
  let w:=scaledPotential C.U C.a
  let f:=meanForce (gibbs w) w
  let a:ℝ≥0:=⟨C.a,C.pars.1.le⟩
  have hL(v:ℝ)(hv:0<v)(hv1:v≤1):LipschitzWith a (f v):=
    actual_meanForce_lipschitz C.hk C.pars.1 C.hU C.hsc C.hlip C.x₀ C.hmode v hv hv1
  have hW(A:Z→ℝ→E)(hA:Weak C A) (p:Z): A p 0=p.2 ∧ ∀t∈Icc (0:ℝ) (1/2),
      HasDerivWithinAt (A p) (-(1:ℝ) • f (1*sqrt (1-t^2)) (p.1+(1*t) • A p t)) (Icc 0 (1/2)) t:=by
    refine ⟨(hA p).1,?_⟩
    intro t ht
    simpa only [force,f,w,axisForce,neg_smul,one_smul] using (hA p).2 t ht
  exact axis_paths_agree S T f (r:=1) zero_lt_one (by norm_num : (0:ℝ)<1/2) (by norm_num) a hL (hW S hS) (hW T hT)

theorem derivative_agree (C:Data d) (S T:Z→ℝ→E) (hS:InitialGenuine C S) (hT:InitialGenuine C T)
    (p:Z) (t:ℝ) (ht:t∈Icc (0:ℝ) (1/2)):
    deriv (S p) t=deriv (T p) t:=by
  rw [(hS.2 p t ht).deriv,(hT.2 p t ht).deriv,agree C S T (weaken C S hS) (weaken C T hT) p t ht]

theorem accuracy (C:Data d) (acc:ℝ):acc≤VisitCoefficientInitialNativeLag.tolerance C acc:=by
  let k:ℝ:=Module.finrank ℝ E
  let P:=VisitFreshMomentPrices.price d 2
  let Q:=VisitFreshMomentPrices.price d 14
  let A:=17*(1+(P+4))+k*512*C.a
  let H:=1280*C.a*(1+(P+4))+(25+k*(1409286144*C.q⁻¹^5*C.a+4*(256*C.a)^2))
  have hprix(j:ℕ):0≤VisitFreshMomentPrices.price d j:=by
    have h:0≤VisitFreshMomentPrices.moment j:=integral_nonneg (fun x=>pow_nonneg (abs_nonneg x) _)
    unfold VisitFreshMomentPrices.price
    positivity
  have hP:0≤P:=hprix 2
  have hQ:0≤Q:=hprix 14
  have hk:0≤k:=by dsimp [k];positivity
  have ha:=C.pars.1.le
  have hq:=C.frame.q_pos.le
  have hA:0≤A:=by dsimp [A];positivity
  change acc≤4+acc+P+Q+A+A*(16+12*P)+4*H^2*P+192*(2*k)^2*(1+sqrt (exp 1))
  linarith only [hP,hQ,hA,show 0≤A*(16+12*P) by positivity,show 0≤4*H^2*P by positivity,
    show 0≤192*(2*k)^2*(1+sqrt (exp 1)) by positivity]

theorem delta (C:Data d) (t:ℝ) (ht:t∈Icc (0:ℝ) (1/2)) (S:Z→ℝ→E) (hS:InitialGenuine C S)
    (Λ:Measure Z) [IsProbabilityMeasure Λ] (ζ:Reduction C.p C.H) (x:E) {p:ℝ} (hp:10≤p):
    deltaEnergy C t Λ ζ 0 x p≤ENNReal.ofReal (
      2*C.a^2*(∫ z,‖B C.frame t x z-S (x,z) t‖^2 ∂stdGaussian E)+
      2*(∫ z,‖deriv (fun v=>B C.frame v x z) t-deriv (S (x,z)) t‖^2 ∂stdGaussian E)):=by
  obtain ⟨A,hA,HA⟩:=VisitCoefficientInitialZeroDelta.actual C
  have hAg:InitialGenuine C A:=⟨hA,fun p t ht=>(HA p.1 t ht).1 p.2⟩
  have he(z:E):A (x,z) t=S (x,z) t:=agree C A S (weaken C A hAg) (weaken C S hS) (x,z) t ht
  have hd(z:E):deriv (A (x,z)) t=deriv (S (x,z)) t:=derivative_agree C A S hAg hS (x,z) t ht
  simpa only [he,hd] using (HA x t ht).2 Λ ζ p hp

theorem score (C:Data d) (t:ℝ) (ht:t∈Icc (0:ℝ) (1/2)) (S:Z→ℝ→E) (hS:InitialGenuine C S)
    (acc:ℝ) (hacc:0≤acc)
    (hfit:∀x,(∫ z,‖B C.frame t x z-S (x,z) t‖^2 ∂stdGaussian E)≤(VisitCoefficientInitialNativeLag.tolerance C acc)⁻¹^322/4)
    (Λ:Measure Z) [IsProbabilityMeasure Λ] (ζ:Reduction C.p C.H) (x:E) {p:ℝ} (hp:10≤p):
    scoreEnergy C t Λ ζ 0 x p≤ENNReal.ofReal ((VisitCoefficientInitialNativeLag.tolerance C acc)⁻¹):=by
  obtain ⟨A,hA,HA⟩:=VisitCoefficientInitialNativeLag.small C ht
  have hAw:Weak C A:=by
    intro p
    refine ⟨(hA p).1,?_⟩;intro v hv
    simpa only [force,neg_smul,one_smul] using (hA p).2 v hv
  have hAfit(y:E):(∫ z,‖A (y,z) t-B C.frame t y z‖^2 ∂stdGaussian E)≤
      (VisitCoefficientInitialNativeLag.tolerance C acc)⁻¹^322/4:=by
    have he(z:E):A (y,z) t=S (y,z) t:=agree C A S hAw (weaken C S hS) (y,z) t ht
    have hpEq:(fun z:E=>‖A (y,z) t-B C.frame t y z‖^2) =
        fun z=>‖B C.frame t y z-S (y,z) t‖^2:=by
      funext z
      rw [he z,norm_sub_rev]
    rw [hpEq]
    exact hfit y
  exact HA acc hacc hAfit Λ ζ x hp

theorem all (target:ℕ):
    ∃B₀:ℕ,∀{d:ℕ} (C:Data d) (_i:Root C.p) (_a:Prefix C.p C.H) (t:ℝ) (_ht:t∈Icc (0:ℝ) (1/2))
      (S:(V (Fin d)×V (Fin d))→ℝ→V (Fin d)) (_hS:InitialGenuine C S),
      let γ:=stdGaussian (V (Fin d))
      let ε:=(base C)⁻¹
      (∀x,(∫ z,‖B C.frame t x z-S (x,z) t‖^2 ∂γ)≤ε^B₀)→
      (∀x,(∫ z,‖deriv (fun v=>B C.frame v x z) t-deriv (S (x,z)) t‖^2 ∂γ)≤ε^B₀)→
      ∀(Λ:Measure (V (Fin d)×V (Fin d))) [IsProbabilityMeasure Λ] (ζ:Reduction C.p C.H) (x:V (Fin d)) {p:ℝ},10≤p→
      scoreEnergy C t Λ ζ 0 x p≤ENNReal.ofReal (ε^target) ∧
      deltaEnergy C t Λ ζ 0 x p≤ENNReal.ofReal (ε^target):=by
  obtain ⟨J,HJ⟩:=VisitCoefficientToleranceDyadic.scheduled target
  let B₀:=max J (target+2)
  refine ⟨B₀,?_⟩
  intro d C i a t ht S hS γ ε Hval Hdot Λ iΛ ζ x p hp
  let D:=base C
  let acc:=D^target
  let z:Row:=⟨d,C,i,a,acc⟩
  have hD:2≤D:=(list_budget C i a).1
  have d0:0<D:=lt_of_lt_of_le (by norm_num) hD
  have ε0:0≤ε:=inv_nonneg.mpr d0.le
  have ε2:ε≤1/2:=by simpa only [one_div] using (inv_le_inv₀ d0 (by norm_num:(0:ℝ)<2)).2 hD
  have ε1:ε≤1:=ε2.trans (by norm_num)
  have acc0:0≤acc:=pow_nonneg d0.le _
  have τp:0<VisitCoefficientInitialNativeLag.tolerance C acc:=(tau_pos z acc0).1
  have hs:ε^B₀≤(VisitCoefficientInitialNativeLag.tolerance C acc)⁻¹^322/4:=
    (pow_le_pow_of_le_one ε0 ε1 (le_max_left _ _)).trans (HJ z acc0 le_rfl).1
  have hinv:(VisitCoefficientInitialNativeLag.tolerance C acc)⁻¹≤ε^target:=by
    change (VisitCoefficientInitialNativeLag.tolerance C acc)⁻¹≤(D⁻¹)^target
    rw [inv_pow]
    exact (inv_le_inv₀ τp (pow_pos d0 _)).2 (accuracy C acc)
  refine ⟨(score C t ht S hS acc acc0 (fun y=>(Hval y).trans hs) Λ ζ x hp).trans (ENNReal.ofReal_le_ofReal hinv),?_⟩
  apply (delta C t ht S hS Λ ζ x hp).trans
  apply ENNReal.ofReal_le_ofReal
  have h0:0≤ε^B₀:=pow_nonneg ε0 _
  have hA:C.a^2≤1:=by simpa only [one_pow] using pow_le_pow_left₀ C.pars.1.le C.pars.2.1 2
  have h4:4*ε^2≤1:=by nlinarith only [pow_le_pow_left₀ ε0 ε2 2]
  calc _≤2*C.a^2*ε^B₀+2*ε^B₀:=add_le_add
        (mul_le_mul_of_nonneg_left (Hval x) (by positivity)) (mul_le_mul_of_nonneg_left (Hdot x) (by norm_num))
       _≤4*ε^B₀:=by nlinarith only [mul_le_mul_of_nonneg_right hA h0]
       _≤4*ε^(target+2):=mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ε0 ε1 (le_max_right _ _)) (by norm_num)
       _=(4*ε^2)*ε^target:=by rw [pow_add];ring
       _≤_:=mul_le_of_le_one_left (pow_nonneg ε0 _) h4
end
end ColdStartV13.VisitCoefficientInitialDyadicFresh
#print axioms ColdStartV13.VisitCoefficientInitialDyadicFresh.all
