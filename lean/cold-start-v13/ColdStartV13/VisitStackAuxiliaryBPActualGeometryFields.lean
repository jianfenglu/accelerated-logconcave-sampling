import ColdStartV13.VisitStackAuxiliaryBPActualCorrectedFields
import ColdStartV13.VisitStackAuxiliaryBPOriginalUFIntegrability
import ColdStartV13.VisitStackAuxiliaryBPActualUFCE

namespace ColdStartV13.VisitStackAuxiliaryBPActualGeometryFields
open MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitNativeTraceRead (peek)
open ColdStartV13.VisitTerminalActualUpperLaw (Block pack unpack)
open ColdStartV13.VisitTerminalCalibratedDirect (hi measurable_hi)
open ColdStartV13.VisitTerminalOriginalPhaseVectors (momentum position)
open ColdStartV13.VisitTerminalPaddedFrame (act ldir rho)
open ColdStartV13.VisitPositionHessianRoot (hessianRoot)
open ColdStartV13.VisitSparePhysical
open ColdStartV13.VisitSubarrayCoordinates (spareCompletion)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitTerminalAllNodeTape (N)
open ColdStartV13.VisitStackAuxiliaryBPObservedMarks (U F0)
open ColdStartV13.VisitStackAuxiliaryBPActualCorrectedFields (old delta err)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.ExponentialSquareMoment (HasMoment)
open ColdStartV13.VisitPostChartFourthTransport (fourth)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open scoped ContDiff Gradient ENNReal NNReal
noncomputable section
set_option maxHeartbeats 550000
universe w
variable {d n : ℕ} {R L : Type w} [NormedAddCommGroup R] [NormedAddCommGroup L]
  [MeasurableSpace R] [BorelSpace R] [SecondCountableTopology R]
  [MeasurableSpace L] [BorelSpace L] [SecondCountableTopology L]
local notation "X" => Space d
local notation "T" => State d (n+1)
local notation "B" => Block d n

/-- Complete fixed-p same-hi geometric interface once the actual
native marked score inequality has been derived. There is no extra
new upper Fisher/momentum moment assumption here: both needed
analytic CE moments come from the very same paid original views. -/
theorem actual (D : Data d) (μ : Measure T) [IsProbabilityMeasure μ] (hm : HasMoment μ)
    (f g : T→ℝ) (hf : ContDiff ℝ 2 f) (hfP : ∀x,0<f x) (h4 : fourth μ f≠⊤)
    (hg : ContDiff ℝ 2 g) (hgP : ∀x,0<g x)
    (hμ : μ=densityLaw (vol d (n+1)) f)
    (C : T≃T) (hI : Continuous C.symm) (J₀ J : X→ℝ)
    (hJ₀ : ContDiff ℝ 2 J₀) (hJ : ContDiff ℝ 2 J) {a : ℝ≥0} (hLip : LipschitzWith a (gradient J))
    (η : Fin n→ℝ) (hη : ∑i,(η i)^2≤1/128) (i : Fin n) {p : ℝ} (hp : 10≤p)
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀x,0<k x)
    (root : B→R) (loc : B→N D.p (D.H-1)→L) (K : ℝ) (hK : 0≤K) :
    let ρ := rho η*spareGain (spareCompletion η) (Fin.last n) (precisionGain p)
    let b := observedColumn (spareCompletion η) (Fin.last n) (precisionGain p)
    let O := hi (fun x : T=>x.1) (fun x j=>peek j.castSucc x) (peek (Fin.last n)) η p
    let ν := μ.prod (stdGaussian X)
    let u₀ := old C b k J₀
    let δ := delta C b k g J₀ J
    let he := err g J η ρ (1/2) i
    (μ.prod (stdGaussian X)).map O=(densityLaw (vol d (n+1)) g).map pack →
    MemLp (u₀ ∘ O) 2 ν → Measurable root → (∀w,Measurable (fun z=>loc z w)) →
    (∫⁻ x,ENNReal.ofReal (‖root (O x)‖^2) ∂ν)≤ENNReal.ofReal (2+4*(D.q⁻¹)^110*K) →
    (∀w,(∫⁻ x,ENNReal.ofReal (‖loc (O x) w‖^2) ∂ν)≤ENNReal.ofReal (2+4*(D.q⁻¹)^110*K)) →
    (∀ᵐ x ∂ν,‖δ (O x)‖^2+‖he (O x)‖^2≤(D.q⁻¹)^23*(‖root (O x)‖^2+∑w,‖loc (O x) w‖^2)) →
    ∃δ' he' : B→X, AEStronglyMeasurable (δ' ∘ O) ν ∧ AEStronglyMeasurable (he' ∘ O) ν ∧
      ν[(position f J ∘ Prod.fst)|MeasurableSpace.comap O inferInstance]=ᵐ[ν] (fun x=>u₀ (O x)+δ' (O x)) ∧
      ν[(momentum f (act η-ldir η) ∘ Prod.fst)|MeasurableSpace.comap O inferInstance]=ᵐ[ν]
        (fun x=>he' (O x)-((1/2:ℝ)*η i) • (u₀ (O x)+δ' (O x))) ∧
      ∀ᵐ x ∂ν,‖δ' (O x)‖^2+‖he' (O x)‖^2≤(D.q⁻¹)^23*(‖root (O x)‖^2+∑w,‖loc (O x) w‖^2) := by
  intro ρ b O ν u₀ δ he hLaw iu mr ml br bl gTest
  let U₁ := U (g ∘ unpack) J
  let F₁ := F0 (g ∘ unpack) η ρ
  let s := (1/2:ℝ)*η i
  have mO : Measurable O :=
    (measurable_hi (fun x : T=>x.1) measurable_fst (fun x j=>peek j.castSucc x)
      (Measurable.of_eval fun j=>(peek j.castSucc).continuous.measurable)
      (peek (Fin.last n)) (peek (Fin.last n)).continuous.measurable η).comp
      (measurable_const.prodMk measurable_id)
  obtain ⟨_,cd,ch⟩ := VisitStackAuxiliaryBPActualCorrectedFields.actual C hI b k hk hkP g hg hgP
    J₀ J hJ₀ hJ η ρ (1/2) i
  have md : AEStronglyMeasurable (δ ∘ O) ν := (cd.measurable.comp mO).aestronglyMeasurable
  have mh : AEStronglyMeasurable (he ∘ O) ν := (ch.measurable.comp mO).aestronglyMeasurable
  have hu (x : B) : U₁ x=u₀ x+δ x := by
    change U₁ x=u₀ x+(U₁ x-u₀ x)
    abel
  have hF (x : B) : F₁ x=he x-s • (u₀ x+δ x) := by
    rw [←hu]
    change F₁ x=F₁ x+s • U₁ x-s • U₁ x
    exact (add_sub_cancel_right _ _).symm
  obtain ⟨iU,iF⟩ := VisitStackAuxiliaryBPOriginalUFIntegrability.actual D ν O
    u₀ δ he U₁ F₁ root loc s K hK iu md mh (mr.comp mO).aestronglyMeasurable
    (fun w=>((ml w).comp mO).aestronglyMeasurable) br bl hu hF gTest
  obtain ⟨eU,eF⟩ := VisitStackAuxiliaryBPActualUFCE.actual μ (densityLaw (vol d (n+1)) g) hm
    f g hf hfP h4 hg hgP hμ rfl η hη hp J hJ hLip hLaw iU iF
  exact ⟨δ,he,md,mh,eU.trans (ae_of_all _ (fun x=>hu (O x))),
    eF.trans (ae_of_all _ (fun x=>hF (O x))),gTest⟩
end
end ColdStartV13.VisitStackAuxiliaryBPActualGeometryFields
#print axioms ColdStartV13.VisitStackAuxiliaryBPActualGeometryFields.actual
