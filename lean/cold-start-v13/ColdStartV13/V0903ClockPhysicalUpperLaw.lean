import ColdStartV13.V0903ClockSpareExchange
import ColdStartV13.V0903TimeOriginalFamily
import ColdStartV13.VisitStackAuxiliaryFixedLengthDensity
import ColdStartV13.VisitTerminalNativeUpperPhysical
import ColdStartV13.VisitTerminalActualPrecisionPrice

/-! The unit filled history and the finite-p upper score used by the
terminal projection are the same observed tape at every physical length.
In particular the equality does not rely on sampling the endpoint s. -/
namespace ColdStartV13.V0903ClockPhysicalUpperLaw
open Set MeasureTheory ProbabilityTheory Real
open VisitArrayConditioning (Space ArraySpace lift)
open VisitNativeAncestralDensity (State vol)
open VisitNativeTraceRead (atom peek)
open VisitRankOneGaussian (replaceProjection)
open VisitSpareAttenuation (attenuateSample)
open VisitTerminalActualUpperLaw (Block pack equiv commutes reads tagged)
open VisitTerminalCalibratedDirect (hi)
open VisitSparePhysical (basis observedColumn spareGain precisionGain)
open VisitSubarrayCoordinates (spareCompletion)
open VisitStackAuxiliaryFixedLengthObservedLaw (wide take observed measurable_take)
open VisitStackAuxiliaryColumnIdentity (physicalCoeffs physical_mass)
open VisitCoefficientPhysicalPath (mass retained_mass)
open VisitStackAuxiliaryFixedLengthColumn (column)
open VisitStackAuxiliaryFullLabels (M)
open VisitObservedPhaseWhite (momentumObservedLaw)
open VisitJointPhaseWhite (Joint)
open VisitAmbientGainPDE (raw)
open VisitChartContinuity (obs)
open RelativeDeBruijn (densityLaw)
open ClockScheduledRetainedColumn (Reduction)
noncomputable section
variable {n d grid h H:ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace (n+1) d
local notation "S" => State d (n+1)
local notation "Γ" => stdGaussian A
local notation "γ" => stdGaussian X

theorem packed (Λ:Measure (X×X))[IsProbabilityMeasure Λ](η:Fin n→ℝ)
    (hm:∑i,(η i)^2≤1/128){p:ℝ}(hp:10≤p)
    (C:S≃S)(hc:Continuous C)
    (hs:∀x,peek (Fin.last n) (C x)=peek (Fin.last n) x)
    (ht:∀x w,C (x+atom (Fin.last n) w)=C x+atom (Fin.last n) w):
    let e:=spareCompletion η
    let β:=precisionGain p
    let b:=observedColumn e (Fin.last n) β
    let μ:=(V0903TimeOriginalFamily.fill Λ e).map C
    let ν:=(((momentumObservedLaw Λ β (sqrt (1-β^2))).prod Γ).map
      (fun z=>(z.1.1,replaceProjection (lift b) z.1.2 z.2))).map C
    let O:=hi (fun y:S=>y.1) (fun y i=>peek i.castSucc y) (peek (Fin.last n)) η p
    (μ.prod γ).map O=ν.map pack:=by
  intro e β b μ ν O
  let j:=Fin.last n
  let σ:=spareGain e j β
  let τ:=sqrt (1-σ^2)
  let J:=lift (d:=d) e
  let K:=lift (d:=d) (basis j)
  let F:(X×X)×A→S:=fun z=>(z.1.1,replaceProjection J z.1.2 z.2)
  let A₁:(X×X)×(A×X)→S:=fun z=>(z.1.1,attenuateSample J K σ τ z.1.2 z.2)
  have mF:Measurable F:=by dsimp [F,replaceProjection];fun_prop
  have mA:Measurable A₁:=by dsimp [A₁,attenuateSample,replaceProjection];fun_prop
  have mP:Measurable (pack (d:=d) (m:=n)):=(equiv d n).continuous.measurable
  have mO:Measurable O:=by
    show Measurable ((VisitTerminalNativeUpperScores.read («S»:=X×(Fin n→X)) σ τ) ∘ Prod.map pack id)
    exact (VisitTerminalNativeUpperScores.read σ τ).continuous.measurable.comp (mP.prodMap measurable_id)
  have u:μ=(Λ.prod Γ).map (C ∘ F):=Measure.map_map hc.measurable mF
  have v:ν.map pack=(Λ.prod ((Γ).prod γ)).map (pack ∘ C ∘ A₁):=by
    have ex:=V0903ClockSpareExchange.actual (d:=d) Λ η hm hp
    change (Λ.prod ((Γ).prod γ)).map A₁=_ at ex
    change ((((momentumObservedLaw _ _ _).prod Γ).map _).map C).map pack=_
    rw [←ex,Measure.map_map mP hc.measurable,Measure.map_map (mP.comp hc.measurable) mA]
    rfl
  have mp:=Measure.map_prod_map (Λ.prod Γ) γ (hc.measurable.comp mF) (measurable_id:Measurable (id:X→X))
  rw [Measure.map_id] at mp
  have as:=measurePreserving_prodAssoc Λ Γ γ
  rw [u,mp,Measure.map_map mO ((hc.measurable.comp mF).prodMap measurable_id),v,←as.map_eq,
    Measure.map_map (mP.comp (hc.measurable.comp mA)) as.measurable]
  congr 1;funext z
  change VisitTerminalNativeUpperScores.read σ τ (pack (C (F z.1)),z.2)=pack (C (A₁ (z.1.1,z.1.2,z.2)))
  rw [show A₁ (z.1.1,z.1.2,z.2)=VisitTerminalActualUpperLaw.step σ τ (F z.1) z.2 from
    tagged η z.1.1.2 z.2 z.1.2 z.1.1.1 σ τ,commutes C hs ht,reads]

/-- The actual two laws required by the E and R conditional expectations,
including at the unsampled endpoint. -/
theorem actual (Λ:Measure (X×X))[IsProbabilityMeasure Λ](hg:1≤grid)
    (ζ:Reduction grid H)(eq:H=h+1){s p:ℝ}(hs:s∈Icc (0:ℝ) (1/16))(hp:10≤p)
    (k:Joint X→ℝ)(hk:ContDiff ℝ 2 k)(pk:∀x,0<k x)
    (lk:(momentumObservedLaw Λ (precisionGain p) (sqrt (1-(precisionGain p)^2))).map
      (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) k)
    (C:State d (M grid h)≃State d (M grid h))(hc:ContDiff ℝ 3 C)(hiC:ContDiff ℝ 3 C.symm)
    (ps:∀x,peek (Fin.last _) (C x)=peek (Fin.last _) x)
    (pt:∀x w,C (x+atom (Fin.last _) w)=C x+atom (Fin.last _) w):
    let ζ':Reduction grid (h+1):=eq ▸ ζ
    let η:=physicalCoeffs ζ' s
    let μ:=(V0903TimeOriginalFamily.fill Λ (spareCompletion η)).map C
    let b:=column ζ' s p
    let O:=hi (fun y:State d (M grid h)=>y.1) (fun y i=>peek i.castSucc y) (peek (Fin.last _)) η p
    (μ.prod γ).map O=(densityLaw (vol d (M grid h)) (obs C (raw k b))).map pack:=by
  intro ζ' η μ b O
  have hm:mass η≤1/128:=by
    change mass (physicalCoeffs ζ' s)≤_
    rw [physical_mass]
    exact (retained_mass hg ζ' s).trans (by nlinarith [mul_nonneg hs.1 (sub_nonneg.mpr hs.2),hs.1,hs.2])
  have u:=packed Λ η hm hp C hc.continuous ps pt
  have r:=VisitStackAuxiliaryFixedLengthRawDraw.actual (d:=d) Λ hg ζ eq hs hp
  have den:=VisitStackAuxiliaryFixedLengthDensity.actual Λ hg ζ eq hs hp k hk pk lk C hc hiC
  have move:(observed Λ ζ s p eq id).map C=observed Λ ζ s p eq C:=
    Measure.map_map hc.continuous.measurable (measurable_take eq)
  rw [←den.1,←move,r]
  exact u

end
end ColdStartV13.V0903ClockPhysicalUpperLaw
#assert_standard_axioms ColdStartV13.V0903ClockPhysicalUpperLaw.actual
