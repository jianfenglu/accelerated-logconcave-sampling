import ColdStartV13.V0903QuantitativeMarked
import ColdStartV13.VisitTerminalBetaFreshRecoverOld
import ColdStartV13.VisitTerminalBetaFullNativeB0Law
import ColdStartV13.VisitTerminalNativeUpperReadFields

/-! Signed terminal mixed moments commute with the literal packing of the
two Gaussian innovations, at the exact 1/p endpoint. The observed joint law
keeps the complete old physical state, including its position. -/
namespace ColdStartV13.V0903QuantitativeDiagonal
open MeasureTheory ProbabilityTheory Real InnerProductSpace
open VisitArrayConditioning (Space)
open VisitNativeAncestralDensity (State)
open VisitTerminalRankLift (gain)
open VisitTerminalPaddedFrame (ncol act ldir rho)
open VisitTerminalCalibratedDirect (lo measurable_lo)
open VisitNativeTraceRead (peek)
open VisitTerminalBetaFullNativeB0Law (pack)
open VisitTerminalBetaFreshRecoverOld (old old_cont)
open VisitTerminalBetaFlatWeakFrame (read)
open VisitTerminalBetaRowNormal (betaPath)
open VisitTerminalFrozenSide (Z side pair)
open VisitTerminalRowLikelihood (var)
open scoped MeasureTheory
noncomputable section
variable {m d : ℕ}
local notation "X" => Space d
local notation "S" => State d (m+1)
local notation "γ" => stdGaussian X

theorem actual (μ : Measure S) [IsProbabilityMeasure μ] (η : Fin m→ℝ) (i : Fin m)
    (hm : ∑j,(η j)^2≤1/128) {p : ℝ} (hp : 10≤p)
    (F G : S→X) (mF : StronglyMeasurable F) (mG : StronglyMeasurable G)
    (iF : Integrable F μ) (iG : Integrable G μ) (Ψ : X×X→ℝ) (mΨ : Continuous Ψ) :
    let b := gain p
    let n := ncol η i
    let e := act η
    let l := ldir η
    let L := lo (fun z:S=>z.1) (fun (z:S)(j:Fin m)=>peek j.castSucc z)
      (fun z:S=>peek (Fin.last m) z) η i (1/p) p
    let T := read (Y:=X) (J:=Fin d) n (betaPath e (e-l) b)
    let P := (μ.prod γ).prod γ
    let Q := ((μ.prod γ).map (pack m d)).prod γ
    let mL := MeasurableSpace.comap L inferInstance
    let mT := MeasurableSpace.comap T inferInstance
    (∫z,Ψ (P[(fun z:Z m d×X=>F z.1.1)|mL] z,P[(fun z:Z m d×X=>G z.1.1)|mL] z) ∂P)=
      ∫z,Ψ (Q[(fun z=>F (old m d z.1))|mT] z,Q[(fun z=>G (old m d z.1))|mT] z) ∂Q := by
  intro b n e l L T P Q
  dsimp only
  let s := fun z:Z m d×X=>z.1.1
  let t := old m d ∘ Prod.fst (β:=X)
  have ms : Measurable s := measurable_fst.comp measurable_fst
  have mt : Measurable t := (old_cont m d).measurable.comp measurable_fst
  have he := VisitTerminalPaddedFrame.dirs η i hm
  let χ := (rho η)⁻¹^2
  have hle : inner ℝ e l=1 := (real_inner_comm l e).trans he.2.2.1
  have hc : inner ℝ (e-l) (e-l)=χ := by
    rw [inner_sub_left,inner_sub_right,inner_sub_right,hle,he.1,he.2.2.1,he.2.1]
    ring
  have horth : inner ℝ e (e-l)=0 := by rw [inner_sub_right,hle,he.1,sub_self]
  have h := VisitTerminalBetaFreshRecoverOld.actual μ n e l χ (by linarith : 0<p) he.1 hc horth
  let H := fun z:Z m d×X=>(side n z.1,VisitTerminalMarkedBayes.center b (1/p) (pair e l z.1)+
    sqrt (var b χ p (1/p)) • z.2)
  have eL : H=L := funext (VisitTerminalOriginalReadSameLo.actual η i (1/p) p)
  have eP : P.map (fun z=>(L z,s z))=Q.map (fun z=>(T z,t z)) := by
    rw [←eL]; exact h
  have mL' : Measurable L := by
    rw [←eL]; unfold H VisitTerminalMarkedBayes.center;fun_prop
  have mT' : Measurable T := T.continuous.measurable
  have es : P.map s=μ := by
    change ((μ.prod γ).prod γ).map ((Prod.fst:Z m d→S) ∘ Prod.fst)=_
    rw [←Measure.map_map measurable_fst measurable_fst,Measure.map_fst_prod,measure_univ,one_smul,
      Measure.map_fst_prod,measure_univ,one_smul]
  have et : Q.map t=μ := by
    have e := congrArg (fun ρ=>Measure.map (Prod.snd : ((X×X)×X)×S→S) ρ) eP
    rwa [Measure.map_map measurable_snd (mL'.prodMk ms),Measure.map_map measurable_snd (mT'.prodMk mt),
      show Prod.snd ∘ (fun z=>(L z,s z))=s from rfl,show Prod.snd ∘ (fun z=>(T z,t z))=t from rfl,es,eq_comm] at e
  have mp : MeasurePreserving t Q μ := ⟨mt,et⟩
  exact V0903QuantitativeMarked.same P Q L s T t mL' ms mT' mt eP F G mF mG
    (mp.integrable_comp_of_integrable iF) (mp.integrable_comp_of_integrable iG) Ψ mΨ

end
end ColdStartV13.V0903QuantitativeDiagonal
#assert_standard_axioms ColdStartV13.V0903QuantitativeDiagonal.actual
