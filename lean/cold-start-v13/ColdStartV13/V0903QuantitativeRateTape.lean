import ColdStartV13.V0903QuantitativeRate
import ColdStartV13.V0903QuantitativeDiagonal
import ColdStartV13.V0903QuantitativeFirstSource
import ColdStartV13.V0903SelectedRates

/-! Native coordinate identification for the signed precision identity.
The gain derivative lives on the packed two-noise chart, but both
squared defects must be measured on the *original* Gaussian tape. The
marked joint law, not just equality of scalar entropies, does this. -/
namespace ColdStartV13.V0903QuantitativeRateTape
open Real Filter MeasureTheory ProbabilityTheory InformationTheory
open VisitArrayConditioning (Space)
open VisitNativeAncestralDensity (State)
open VisitTerminalPaddedFrame (act ldir ncol rho dirs)
open VisitTerminalCalibratedDirect (lo)
open VisitTerminalOriginalPhaseVectors (momentum)
open VisitTerminalBPPaddedMomentum (New)
open VisitTerminalFrozenSide (Z side slot pair)
open VisitTerminalBetaFullNativeB0Law (pack)
open VisitTerminalBetaFreshRecoverOld (old old_cont)
open VisitTerminalBetaFlatWeakFrame (read)
open VisitTerminalBetaRowNormal (betaPath)
open VisitTerminalBetaPhysicalKeepRead (after)
open VisitTerminalRankLift (gain)
open VisitTerminalRowLikelihood (var)
open VisitNativeTraceRead (peek)
open V0903QuantitativeFirstSource (diagonalKL fullKL)
open HeatTail (heatLaw)
open GibbsCurvature (gibbs scaledPotential)
open ClockScheduledHstarPrice (Data)
open scoped Topology MeasureTheory
noncomputable section
variable {m d:ℕ}
local notation "X" => Space d
local notation "S" => State d (m+1)
local notation "γ" => stdGaussian X

theorem same (μ:Measure S)[IsProbabilityMeasure μ](η:Fin m→ℝ)(i:Fin m)
    (mass:∑j,(η j)^2≤1/128){p:ℝ}(hp:0<p):
    let n:=ncol η i
    let e:=act η
    let l:=ldir η
    let L:=lo (fun z:S=>z.1) (fun z j=>peek j.castSucc z) (peek (Fin.last m)) η i (1/p) p
    let T:=read (Y:=X) (J:=Fin d) n (betaPath e (e-l) (gain p))
    Measurable L ∧ ((μ.prod γ).prod γ).map L=(((μ.prod γ).map (pack m d)).prod γ).map T:=by
  intro n e l L T
  have he:=dirs η i mass
  let χ:=(rho η)⁻¹^2
  have hle:inner ℝ e l=1:=(real_inner_comm l e).trans he.2.2.1
  have hc:inner ℝ (e-l) (e-l)=χ:=by
    rw [inner_sub_left,inner_sub_right,inner_sub_right,hle,he.1,he.2.2.1,he.2.1];ring
  have ho:inner ℝ e (e-l)=0:=by rw [inner_sub_right,hle,he.1,sub_self]
  let H:=fun z:Z m d×X=>(side n z.1,VisitTerminalMarkedBayes.center (gain p) (1/p) (pair e l z.1)+
    sqrt (var (gain p) χ p (1/p)) • z.2)
  have hl:H=L:=funext (VisitTerminalOriginalReadSameLo.actual η i (1/p) p)
  have mL:Measurable L:=by rw [←hl];unfold H VisitTerminalMarkedBayes.center;fun_prop
  refine ⟨mL,?_⟩
  have h:=VisitTerminalBetaFreshRecoverOld.actual μ n e l χ hp he.1 hc ho
  change ((μ.prod γ).prod γ).map (fun z=>(H z,z.1.1))=
    (((μ.prod γ).map (pack m d)).prod γ).map (fun z=>(T z,old m d z.1)) at h
  rw [hl] at h
  have mL' : Measurable (fun z : Z m d×X=>(L z,z.1.1)) :=
    mL.prodMk (measurable_fst.comp measurable_fst)
  have mT' : Measurable (fun z : (X×New m d)×X=>(T z,old m d z.1)) :=
    T.continuous.measurable.prodMk ((old_cont m d).measurable.comp measurable_fst)
  have eq:=congrArg (fun v:Measure (((X×X)×X)×S)=>v.map Prod.fst) h
  rwa [Measure.map_map measurable_fst mL',Measure.map_map measurable_fst mT'] at eq

set_option maxHeartbeats 900000 in
/-- All rate witnesses in this bridge are separately provided by the
original selected tape theorems. The upper and the physical shear
derivatives are in p, and the diagonal derivative is in the OU gain;
their normalization is retained exactly. -/
theorem actual (D:Data d)(μ:Measure S)[IsProbabilityMeasure μ](f:S→ℝ)
    (η:Fin m→ℝ)(i:Fin m)(mass:∑j,(η j)^2≤1/128){p:ℝ}(hp:10≤p)
    (rates:V0903SelectedRates.Rates D μ f η i p)
    (marks:∀r,Continuous (momentum f r) ∧ MemLp (momentum f r) 2 μ):
    let n:=ncol η i
    let e:=act η
    let l:=ldir η
    let b:=gain p
    let prior:=gibbs (scaledPotential D.U D.a)
    let prior':=heatLaw prior ((sqrt (1-(1/2:ℝ)^2))^2)
    let H:=fun q=>(fullKL prior' μ η q).toReal
    let H₁:=fun q=>(diagonalKL prior' μ η i q).toReal
    let B:=μ.prod γ
    let P:=B.prod γ
    let Q:=(B.map (pack m d)).prod γ
    let R:=fun t=>read (Y:=X) (J:=Fin d) n (betaPath e 0 t)
    let ref:=(prior'.prod γ).prod γ
    let K:=fun q=>(klDiv (Q.map (R (gain q))) ref).toReal-
      (klDiv (Q.map (after (1/2) ∘ R (gain q))) ((heatLaw prior 1).prod γ)).toReal
    let L:=lo (fun z:S=>z.1) (fun z j=>peek j.castSucc z) (peek (Fin.last m)) η i (1/p) p
    let row:=MeasurableSpace.comap L inferInstance
    let A:=fun z:Z m d×X=>momentum f l z.1.1
    let raw:=fun z:Z m d×X=>b • (A z+(1+1/p) • momentum f (e-l) z.1.1)
    let w:=P[raw|row]
    let w₀:=V0903ShearDefect.momentum B (side n) (slot e) b
    let wₓ:=V0903ShearDefect.momentum B (V0903PhysicalD2.shear (1/2) ∘ side n) (slot e) b
    ∀zβ:Z m d×X→X, MemLp zβ 2 P → P[A|row]=ᵐ[P] P[zβ|row] →
    DifferentiableAt ℝ H p → 2*(1+p)^2*deriv H p=∫z,‖zβ z‖^2 ∂P →
    let loss:=H-H₁+K
    DifferentiableAt ℝ loss p ∧ 2*(1+p)^2*deriv loss p=
      (∫z,‖zβ z-b⁻¹ • w z‖^2 ∂P)+b⁻¹^2*(∫z,‖w₀ z-wₓ z‖^2 ∂P):=by
  intro n e l b prior prior' H H₁ B P Q R ref K L row A raw w w₀ wₓ zβ izβ tower dH rate loss
  let : MeasurableSpace (Z m d×X) := Prod.instMeasurableSpace
  let S₁:=fun t=>read (Y:=X) (J:=Fin d) n (betaPath e (e-l) t)
  let Hflat:=fun t=>(klDiv (Q.map (S₁ t)) ref).toReal
  let F:=momentum f l
  let G:=fun y:S=>b • (F y+(1+1/p) • momentum f (e-l) y)
  have cF:Continuous F:=(marks l).1
  have cG:Continuous G:=by
    change Continuous (b • (F + (1+1/p:ℝ) • momentum f (e-l)))
    exact (cF.add ((marks (e-l)).1.const_smul (1+1/p:ℝ))).const_smul b
  have lF : MemLp F 2 μ := (marks l).2
  have lG : MemLp G 2 μ := by
    change MemLp (b • (F + (1+1/p:ℝ) • momentum f (e-l))) 2 μ
    exact (lF.add ((marks (e-l)).2.const_smul (1+1/p:ℝ))).const_smul b
  let Ψ:=fun t:X×X=>inner ℝ t.2 ((2:ℝ) • t.1-b⁻¹ • t.2)
  have hΨ:Continuous Ψ:=by unfold Ψ;fun_prop
  have pair:=V0903QuantitativeDiagonal.actual μ η i mass hp F G cF.stronglyMeasurable cG.stronglyMeasurable
    (lF.integrable (by norm_num)) (lG.integrable (by norm_num)) Ψ hΨ
  obtain ⟨⟨_,dr⟩,dK,k'⟩:=rates
  have dR:HasDerivAt Hflat (∫z,inner ℝ (w z) ((2:ℝ) • P[A|row] z-b⁻¹ • w z) ∂P) b:=
    dr.congr_deriv pair.symm
  have hn:= (same μ η i mass (by linarith : 0<p)).1.comap_le
  have iraw:MemLp raw 2 P:=(lG.comp_measurePreserving (f:=Prod.fst) measurePreserving_fst).comp_measurePreserving
    (f:=Prod.fst) measurePreserving_fst
  have iw:MemLp w 2 P:=OUProjection.memLp_condExp hn iraw
  have v:=V0903QuantitativeRate.actual P row hn A zβ w izβ iw stronglyMeasurable_condExp tower H Hflat K
    (by linarith : 0<p) dH rate dR dK k'
  have eq:H-H₁+K=ᶠ[𝓝 p] H-(Hflat ∘ gain)+K:=by
    filter_upwards [eventually_gt_nhds (by linarith : 0<p)] with q hq
    have ql: (diagonalKL prior' μ η i q).toReal=Hflat (gain q):=by
      let Lq := lo (fun z:S=>z.1) (fun z j=>peek j.castSucc z) (peek (Fin.last m)) η i (1/q) q
      have he : P.map Lq=Q.map (S₁ (gain q)) := (same μ η i mass hq).2
      change (klDiv (P.map Lq) ref).toReal=(klDiv (Q.map (S₁ (gain q))) ref).toReal
      exact congrArg (fun M => (klDiv M ref).toReal) he
    change H q-(diagonalKL prior' μ η i q).toReal+K q=H q-Hflat (gain q)+K q
    rw [ql]
  exact ⟨v.1.congr_of_eventuallyEq eq,by rw [eq.deriv_eq];exact v.2⟩
end
end ColdStartV13.V0903QuantitativeRateTape
#assert_standard_axioms ColdStartV13.V0903QuantitativeRateTape.same
#assert_standard_axioms ColdStartV13.V0903QuantitativeRateTape.actual
