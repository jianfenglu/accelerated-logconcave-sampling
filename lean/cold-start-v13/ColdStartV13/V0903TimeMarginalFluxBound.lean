import ColdStartV13.V0903TimeWindowJoint
import ColdStartV13.V0903TimeMarginal
import ColdStartV13.VisitTerminalBetaEntropyAbsoluteDomain
import ColdStartV13.VisitFiniteGaussianProjection
import ColdStartV13.StandardAxiomAudit

namespace ColdStartV13.V0903TimeMarginalFluxBound
open Real Set Filter MeasureTheory ProbabilityTheory InformationTheory ContinuousLinearMap
open V0903TimeWindow (window)
open RelativeDeBruijn (logRatio)
open VisitArrayConditioning (Space)
open VisitTerminalBetaGaussianMassMeasure (HasGaussianMass)
open VisitFiniteGaussianProjection (TameRatio)
open scoped Topology
noncomputable section
variable {S E D : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [MeasurableSpace S] [BorelSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [MeasurableSpace D] [BorelSpace D]
    [FiniteDimensional ℝ S] [FiniteDimensional ℝ E] [FiniteDimensional ℝ D]
    {d : ℕ}
local notation "X" => Space d
local notation "Tape" => (S×X)×X

omit [MeasurableSpace S] [BorelSpace S] [FiniteDimensional ℝ S] [FiniteDimensional ℝ E] [FiniteDimensional ℝ D] in
/-- The absolute value of the true Haar KL flux is uniformly bounded on a
neighborhood of the current clock, explicitly including neighborhoods of
both ends of the physical interval. This is a local domination statement,
not the false claim that the signed derivative is continuous in the clock
from pointwise-in-time continuity of its density. -/
theorem actual (n:Measure E)(hn:HasGaussianMass n)(q:Measure D)[SFinite q](hq:HasGaussianMass q)
    (hqP:∀b:ℝ,0<b→0<∫y:D,exp (-b*‖y‖^2) ∂q) (dropMap:Tape≃ₗᵢ[ℝ]E×D)
    (f j : ℝ→S→ℝ) (A B : ℝ→S→L[ℝ]X) (u : ℝ→ℝ) (v : ℝ) {s : ℝ}
    (hA : ContDiffAt ℝ 1 A s) (hB : ContDiffAt ℝ 1 B s) (hu : ContDiffAt ℝ 1 u s) (huP : 0<u s) (hv : 0<v)
    {L U H a b : ℝ} (hL : 0<L) (hU : 0<U) (hH : 0≤H) (ha : 0<a) (hb : 0<b)
    (hOld : ∀ᶠ t in 𝓝 s, Continuous (f t) ∧ Continuous (j t) ∧ ∀z,HasDerivAt (fun r=>f r z) (j t z) t ∧
      L*exp (-b*‖z‖^2)≤f t z ∧ f t z≤U*exp (-a*‖z‖^2) ∧ ‖j t z‖≤H*exp (-a*‖z‖^2))
    (g : E→ℝ) (hg : TameRatio g 1) :
    let F := fun t (w:Tape)=>(f t w.1.1*window (u t) (A t w.1.1) w.1.2)*window v (B t w.1.1) w.2
    let J := fun t (w:Tape)=>deriv (fun r=>F r w) t
    let p := fun t x=>∫y,F t (dropMap.symm (x,y)) ∂q
    let dp := fun t x=>∫y,J t (dropMap.symm (x,y)) ∂q
    ∃C≥0,∀ᶠ t in 𝓝 s,‖∫x,dp t x*logRatio (p t) g x ∂n‖≤C := by
  intro F J p dp
  obtain ⟨l,hl,c,hc,k,hk,r,hr,t₀,ht₀,H₁⟩ := V0903TimeWindowJoint.append f j A u hA hu huP hL hU hH ha hb hOld
  let B' := fun t=>(B t).comp (fst ℝ S X)
  have hB' : ContDiffAt ℝ 1 B' s := hB.clm_comp contDiffAt_const
  obtain ⟨l',hl',c',hc',k',hk',r',hr',t₁,ht₁,H₂⟩ := V0903TimeWindowJoint.append _ _ B' (fun _=>v) hB'
    contDiffAt_const hv hl hc hk hr ht₀ H₁
  have near : ∀ᶠ t in 𝓝 s,Continuous (F t) ∧ Continuous (J t) ∧ ∀z,HasDerivAt (fun u=>F u z) (J t z) t ∧
      l'*exp (-t₁*‖z‖^2)≤F t z ∧ F t z≤c'*exp (-r'*‖z‖^2) ∧ ‖J t z‖≤k'*exp (-r'*‖z‖^2) := by
    filter_upwards [H₂] with t ht
    obtain ⟨hf,hj,H⟩ := ht
    have e (z:Tape) := (H z).1.deriv
    refine ⟨hf,?_,?_⟩
    · convert hj using 1
      exact funext e
    · intro z
      have E : J t z=_ := (H z).1.deriv
      exact ⟨(H z).1.congr_deriv E.symm,(H z).2.1,(H z).2.2.1,E.symm ▸ (H z).2.2.2⟩
  obtain ⟨δ,hδ,good⟩:=Metric.mem_nhds_iff.mp near
  let I:=Metric.ball s δ
  have env (t) (ht:t∈I) (z:E×D) :
      l'*exp (-t₁*‖z‖^2)≤F t (dropMap.symm z) ∧ F t (dropMap.symm z)≤c'*exp (-r'*‖z‖^2) ∧
      ‖J t (dropMap.symm z)‖≤k'*exp (-r'*‖z‖^2) := by simpa only [dropMap.symm.norm_map] using ((good ht).2.2 (dropMap.symm z)).2
  obtain ⟨Lp,hLp,Up,hUp,Hp,hHp,bounds⟩ := V0903TimeMarginal.actual q hq hqP (fun t=>F t ∘ dropMap.symm)
    (fun t=>J t ∘ dropMap.symm) I Metric.isOpen_ball hl' hc' hk' hr' ht₁
    (fun t ht=>⟨(good ht).1.comp dropMap.symm.continuous,(good ht).2.1.comp dropMap.symm.continuous⟩)
    (fun t ht z=>((good ht).2.2 (dropMap.symm z)).1) env
  obtain ⟨cG,U,L,a,b,_,uG,lG,aG,bG,_,gu,gl,_⟩:=hg
  obtain ⟨pg,_,_,G,iG,bG'⟩:=VisitTerminalBetaEntropyAbsoluteDomain.actual n hn p dp g I (fun t ht=>(bounds t ht).1)
    cG.continuous hLp hUp hHp (by positivity) ht₁ lG uG aG bG (fun t ht x=>((bounds t ht).2.2 x).2) (fun x=>⟨gl x,gu x⟩)
  refine ⟨∫x,‖G x‖ ∂n,integral_nonneg (fun _=>norm_nonneg _),?_⟩
  filter_upwards [Metric.ball_mem_nhds s hδ] with t ht
  have pos (x:E):0<p t x:=(mul_pos hLp (exp_pos _)).trans_le ((bounds t ht).2.2 x).2.1
  have meas:Continuous (fun x=>dp t x*logRatio (p t) g x):=(bounds t ht).2.1.mul
    (((bounds t ht).1.log (fun x=>(pos x).ne')).sub (cG.continuous.log (fun x=>(pg x).ne')))
  have le (x:E):‖dp t x*logRatio (p t) g x‖≤‖G x‖:=(bG' x t ht).trans (le_abs_self _)
  have int:Integrable (fun x=>dp t x*logRatio (p t) g x) n := iG.norm.mono' meas.aestronglyMeasurable (ae_of_all _ le)
  exact (norm_integral_le_integral_norm _).trans (integral_mono int.norm iG.norm le)

end
end ColdStartV13.V0903TimeMarginalFluxBound
#assert_standard_axioms ColdStartV13.V0903TimeMarginalFluxBound.actual
