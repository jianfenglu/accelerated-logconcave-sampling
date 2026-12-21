import ColdStartV13.V0903OldPhysicalKL
import ColdStartV13.VisitTerminalNativeUpperReadFields
import ColdStartV13.StandardAxiomAudit

/-! The h=0 sampled entropy from the fibre LSI is exactly the entropy
appearing in the precision derivative. This includes its reference and
finiteness on the original physical tape, not simply a sign bound. -/
namespace ColdStartV13.V0903QuantitativePhysicalLoss
open Real MeasureTheory ProbabilityTheory InformationTheory
open VisitArrayConditioning (Space)
open VisitNativeAncestralDensity (State vol)
open VisitTerminalPaddedFrame (act ldir ncol rho dirs)
open VisitTerminalFrozenSide (side slot pair)
open VisitTerminalBPPaddedMomentum (New)
open VisitFiniteGaussianProjection (TameRatio)
open VisitTerminalCalibratedDirect (lo)
open VisitTerminalRankLift (gain)
open VisitTerminalRowLikelihood (var)
open VisitTerminalBetaFullNativeB0Law (pack)
open VisitTerminalBetaFlatWeakFrame (read)
open VisitTerminalBetaRowNormal (betaPath)
open VisitTerminalBetaPhysicalKeepRead (after)
open VisitNativeTraceRead (peek)
open V0903PhysicalD2 (shear)
open V0903SampledOU (draw)
open HeatTail (heatLaw)
open RelativeDeBruijn (densityLaw)
open scoped ENNReal
noncomputable section
variable {d m:ℕ}
local notation "X" => Space d
local notation "S" => State d (m+1)
local notation "γ" => stdGaussian X

theorem actual (μ:Measure S)[IsProbabilityMeasure μ](hm:ExponentialSquareMoment.HasMoment μ)
    (f:S→ℝ)(lf:μ=densityLaw (vol d (m+1)) f)(cf:ContDiff ℝ 2 f)(pf:∀z,0<f z)(tf:TameRatio f 1)
    (η:Fin m→ℝ)(i:Fin m)(mass:∑j,(η j)^2≤1/128)(prior:Measure X)[IsProbabilityMeasure prior]
    {r c p:ℝ}(hr:0<r)(hc:0≤c)(hsc:r^2+c^2=1)(hp:0<p):
    let n:=ncol η i
    let e:=act η
    let b:=gain p
    let B:=μ.prod γ
    let P:=B.prod γ
    let Q:=(B.map (pack m d)).prod γ
    let T:=lo (fun z:S=>z.1) (fun z j=>peek j.castSucc z) (peek (Fin.last m)) η i 0 p
    let F:=read (Y:=X) (J:=Fin d) n (betaPath e 0 b)
    let s:=after (E:=X) c
    let R:=((heatLaw prior (r^2)).prod γ).prod γ
    let R':=(heatLaw prior 1).prod γ
    P.map T=Q.map F ∧ P.map (s ∘ T)=Q.map (s ∘ F) ∧ R.map s=R' ∧
      klDiv (P.map T) R≠⊤ ∧ klDiv (P.map (s ∘ T)) R'≠⊤:=by
  intro n e b B P Q T F s R R'
  let l:=ldir η
  let χ:=(rho η)⁻¹^2
  let H:=fun z:(S×X)×X=>(side n z.1,V0903OUFibre.observe b (slot e z.1,z.2))
  have hv:var b χ p 0=1-b^2:=by
    dsimp only [var]
    rw [zero_pow (by decide),mul_zero,sub_zero,VisitTerminalJointFactor.gain_sq hp]
    field_simp [hp.ne',show 1+p≠0 by linarith];ring
  have eq:T=H:=by
    funext z
    calc
      T z = (side n z.1,VisitTerminalMarkedBayes.center b 0 (pair e l z.1)+sqrt (var b χ p 0) • z.2) :=
        (VisitTerminalOriginalReadSameLo.actual η i 0 p z).symm
      _ = H z := by
        rw [hv]
        simp [H,VisitTerminalMarkedBayes.center,V0903OUFibre.observe,VisitTerminalFrozenSide.pair]
  have mT:Measurable T:=by rw [eq];dsimp [H,V0903OUFibre.observe];fun_prop
  have mF:Measurable F:=F.continuous.measurable
  have h0:=V0903PhysicalD2.same μ n e (dirs η i mass).1 c b
  have m₀:P.map T=Q.map F:=by rw [eq,h0.1];rfl
  have m₁:P.map (s ∘ T)=Q.map (s ∘ F):=by rw [←Measure.map_map s.continuous.measurable mT,m₀,Measure.map_map s.continuous.measurable mF]
  let prior':=heatLaw prior (r^2)
  let : IsProbabilityMeasure prior':=HeatEndpoint.isProbabilityMeasure_heatLaw _ _
  let A:=prior'.prod γ
  have mr:R.map s=R':=by
    change (A.prod γ).map (Prod.map (shear c) (id:X→X))=_
    rw [←Measure.map_prod_map A γ (shear c).continuous.measurable measurable_id,Measure.map_id,
      show A.map (shear c)=heatLaw prior 1 from V0903PhysicalD2.target prior hc hsc]
  have hfin:=V0903OldPhysicalKL.actual μ hm f lf cf pf tf prior hr η i mass
  have bb:b∈Set.Ioo (0:ℝ) 1:=by
    refine ⟨sqrt_pos.mpr (div_pos hp (by linarith)),?_⟩
    have t:b^2<1:=by rw [VisitTerminalJointFactor.gain_sq hp]; exact (div_lt_one (by linarith)).2 (by linarith)
    exact (lt_of_le_of_lt (le_abs_self _) ((sq_lt_one_iff_abs_lt_one b).mp t))
  have u:klDiv (P.map T) R≠⊤:=by
    rw [m₀,h0.1]
    exact (V0903SampledOU.rate B A (side n) (slot e) (side n).continuous.measurable (slot e).continuous.measurable hfin bb).1
  have ru:=klDiv_map_le (P.map T) R s.continuous.measurable
  rw [mr,Measure.map_map s.continuous.measurable mT] at ru
  exact ⟨m₀,m₁,mr,u,ne_top_of_le_ne_top u ru⟩
end
end ColdStartV13.V0903QuantitativePhysicalLoss
#assert_standard_axioms ColdStartV13.V0903QuantitativePhysicalLoss.actual
