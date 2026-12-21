import ColdStartV13.StandardAxiomAudit
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring
import ColdStartV13.VisitNativeTranslatedReference
import ColdStartV13.VisitReducedPaddedRows
import ColdStartV13.VisitReducedArrayGainGeometry
import ColdStartV13.V0808InitialNativePositionSplit
import ColdStartV13.V0808InitialPositionSelectedChart
import ColdStartV13.V0808InitialHEBReadEquality
import ColdStartV13.V0808InitialThinFalsePrice

set_option maxHeartbeats 1500000

/-! Actual scheduled held-position false lag on the original Γ. -/

/-! Thin selected held-position proof with exact private local adapters grouped together.
The independent audit checks the selected position theorem and its whole dependency chain. -/

namespace ColdStartV13.V0808InitialFixedLogConstant
open InnerProductSpace
open scoped Gradient
noncomputable section
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

theorem actual (f g : X→ℝ) (hf : ∀x,0<f x) (hg : ∀x,0<g x)
    {B C D : ℝ} (hB : 0<B) (hC : 0<C) (hD : 0<D) (x : X) :
    gradient (fun q=>Real.log ((f q/B)/(g q*C))) x =
    gradient (fun q=>Real.log (f q/(g q*D))) x := by
  let G := fun q=>Real.log (f q/(g q*D))
  let c := Real.log D-Real.log B-Real.log C
  have hEq : (fun q=>Real.log ((f q/B)/(g q*C)))=fun q=>G q+c := by
    funext q
    dsimp only [G,c]
    rw [Real.log_div (div_pos (hf q) hB).ne' (mul_pos (hg q) hC).ne',
      Real.log_div (hf q).ne' hB.ne',Real.log_mul (hg q).ne' hC.ne',
      Real.log_div (hf q).ne' (mul_pos (hg q) hD).ne',Real.log_mul (hg q).ne' hD.ne']
    ring
  rw [hEq]
  change (toDual ℝ X).symm (fderiv ℝ (fun q=>G q+c) x)=
    (toDual ℝ X).symm (fderiv ℝ G x)
  rw [fderiv_add_const]

end
end ColdStartV13.V0808InitialFixedLogConstant
#assert_standard_axioms ColdStartV13.V0808InitialFixedLogConstant.actual
#print axioms ColdStartV13.V0808InitialFixedLogConstant.actual

/-! For a held entire observed array, the native conditional Haar log and
the full observed relative log differ by a literal scalar constant.
No general side disintegration or conditional derivative is assumed here. -/
namespace ColdStartV13.V0808InitialFixedArrayPosition
open MeasureTheory ProbabilityTheory InnerProductSpace
open scoped Gradient
open ColdStartV13.VisitArrayConditioning (Space ArraySpace)
open ColdStartV13.VisitNativeAncestralDensity (State)
open ColdStartV13.VisitNativeTranslatedReference (ref)
open ColdStartV13.VisitComplementDensity (stdDensity stdDensity_pos)
open ColdStartV13.HeatEquation (density gaussian_density_contDiff_pos)
noncomputable section
variable {d n : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace n d

def held (P : Measure X) (r : ℝ) (T : A→L[ℝ]X) (f : State d n→ℝ)
    (Y : A) (v : X) (B : ℝ) (x : X) :=
  Real.log ((f (x,Y)/B)/(density P r (x+T Y)*stdDensity v))

/-- The old position gradient holds every observed coordinate fixed. The side
mass and spare reference are arbitrary positive constants for this derivative;
there is no independent assumption about the value of a score. -/
theorem actual (P : Measure X) [IsProbabilityMeasure P] {r : ℝ} (hr : 0<r)
    (T : A→L[ℝ]X) (f : State d n→ℝ) (hf : ∀y,0<f y)
    (Y : A) (v : X) {B : ℝ} (hB : 0<B) (x : X) :
    gradient (held P r T f Y v B) x =
    gradient (fun q : X=>Real.log (f (q,Y)/ref P r T (q,Y))) x := by
  exact V0808InitialFixedLogConstant.actual (fun q=>f (q,Y)) (fun q=>density P r (q+T Y))
    (fun q=>hf (q,Y)) (fun q=>(gaussian_density_contDiff_pos P hr).2 _) hB
    (stdDensity_pos v) (stdDensity_pos Y) x

end
end ColdStartV13.V0808InitialFixedArrayPosition
#assert_standard_axioms ColdStartV13.V0808InitialFixedArrayPosition.actual
#print axioms ColdStartV13.V0808InitialFixedArrayPosition.actual

/-! Exact coefficient at the physical root; no geometric-table mass bound or
local-path theorem is needed when the coefficient read is not the spare. -/
namespace ColdStartV13.V0808InitialNativeRootAmplitude
open ColdStartV13.VisitReducedInitialRow (paddedRows paddedCoeff paddedCoeff_initial)
open ColdStartV13.VisitReducedArrayGainGeometry (reduced)
open ColdStartV13.VisitSubarrayCoordinates (spareCompletion)
open ColdStartV13.VisitSparePhysical (precisionGain observedColumn scaledSpare)
open ColdStartV13.VisitOuterArithmetic (sampleLength)
open private precisionGain_bounds from ColdStartV13.VisitSparePhysical
noncomputable section

theorem root_native (grid H nw : ℕ) (g₁ g₂ : ℝ) {p : ℝ} (hp : 10≤p) :
    let n := (paddedRows grid H nw g₁ g₂).length
    let i : Fin n := ⟨0,by simp [n,paddedRows]⟩
    ∀ ζ : Fin n→ℝ, ζ i=1 →
      precisionGain p *
          observedColumn (spareCompletion (reduced (paddedCoeff grid H nw g₁ g₂) ζ))
            (Fin.last n) (precisionGain p) (0:Fin (n+1)) =
        sampleLength (1/16) g₁ g₂ := by
  intro n i ζ hζ
  have h0 : (0:Fin (n+1))=i.castSucc := Fin.ext rfl
  rw [h0]
  simp only [observedColumn,scaledSpare,Fin.castSucc_ne_last,ite_false,
    spareCompletion,Fin.snoc_castSucc]
  rw [←mul_div_assoc,mul_div_cancel_left₀ _ (precisionGain_bounds hp).1.ne',
    reduced,hζ,one_mul]
  exact paddedCoeff_initial grid H nw g₁ g₂

end
end ColdStartV13.V0808InitialNativeRootAmplitude
#assert_standard_axioms ColdStartV13.V0808InitialNativeRootAmplitude.root_native
#print axioms ColdStartV13.V0808InitialNativeRootAmplitude.root_native

/-! Measurability on the physical three-read for the actual positional
lag. No kernel-specific version is selected to obtain measurability. -/
namespace ColdStartV13.V0808InitialNativePositionLagBorel
open MeasureTheory InnerProductSpace ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.V0808InitialNativePositionSplit (lag carry)
open ColdStartV13.V0808InitialNativePositionGauge (gauge)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "Q" => (X×(X×X))

theorem continuous (P : Measure X) (D : X→X≃X) (t s : ℝ)
    (hD : ContDiff ℝ 2 (fun y : X×X=>D y.1 y.2))
    (hDi : ContDiff ℝ 2 (fun y : X×X=>(D y.1).symm y.2))
    (hG : ContDiff ℝ 2 (gauge P (fun y : X×X=>D y.1 y.2) t)) :
    Continuous (lag P D t s) := by
  let ex : Q→X×X := fun q=>(q.1,q.2.1)
  let A : (X×X)→ℝ := gauge P (fun y : X×X=>D y.1 y.2) t
  let T : Q→X×X := fun q=>(q.1,D q.1 q.2.1)
  let K : Q→(X→L[ℝ]X) := fun q=>carry D q.1 q.2.1
  have hEx : Continuous ex := continuous_fst.prodMk continuous_snd.fst
  have hT : Continuous T := continuous_fst.prodMk (hD.continuous.comp hEx)
  have hRaw : Continuous (fderiv ℝ (fun y : X×X=>(D y.1).symm y.2)) :=
    hDi.continuous_fderiv (by norm_num)
  have hK : Continuous K := (hRaw.comp hT).clm_comp continuous_const
  have hId : Continuous (fun _ : Q=>ContinuousLinearMap.id ℝ X) := continuous_const
  have hPres : Continuous (fun q : Q=>(ContinuousLinearMap.id ℝ X).prod (K q)) :=
    (ContinuousLinearMap.prodL (𝕜:=ℝ) (E:=X) (F:=X) (G:=X) ℝ).continuous.comp (hId.prodMk hK)
  have hF : Continuous (fun q : Q=>(fderiv ℝ A (ex q)).comp ((ContinuousLinearMap.id ℝ X).prod (K q))) :=
    ((hG.continuous_fderiv (by norm_num)).comp hEx).clm_comp hPres
  have hZ : Continuous (fun q : Q=>(innerSL ℝ q.2.2).comp (K q)) :=
    ((innerSL ℝ (E:=X)).continuous.comp continuous_snd.snd).clm_comp hK
  exact (toDual ℝ X).symm.continuous.comp (hF.add (hZ.const_smul s))

theorem joint (P : Measure X) (D : X→X≃X) (t : ℝ)
    (hD : ContDiff ℝ 2 (fun y : X×X=>D y.1 y.2))
    (hDi : ContDiff ℝ 2 (fun y : X×X=>(D y.1).symm y.2))
    (hG : ContDiff ℝ 2 (gauge P (fun y : X×X=>D y.1 y.2) t)) :
    Continuous (fun q : ℝ×Q=>lag P D t q.1 q.2) := by
  let ex : Q→X×X := fun q=>(q.1,q.2.1)
  let A : (X×X)→ℝ := gauge P (fun y : X×X=>D y.1 y.2) t
  let T : Q→X×X := fun q=>(q.1,D q.1 q.2.1)
  let K : Q→(X→L[ℝ]X) := fun q=>carry D q.1 q.2.1
  have hEx : Continuous ex := continuous_fst.prodMk continuous_snd.fst
  have hT : Continuous T := continuous_fst.prodMk (hD.continuous.comp hEx)
  have hRaw : Continuous (fderiv ℝ (fun y : X×X=>(D y.1).symm y.2)) :=
    hDi.continuous_fderiv (by norm_num)
  have hK : Continuous K := (hRaw.comp hT).clm_comp continuous_const
  have hId : Continuous (fun _ : Q=>ContinuousLinearMap.id ℝ X) := continuous_const
  have hPres : Continuous (fun q : Q=>(ContinuousLinearMap.id ℝ X).prod (K q)) :=
    (ContinuousLinearMap.prodL (𝕜:=ℝ) (E:=X) (F:=X) (G:=X) ℝ).continuous.comp (hId.prodMk hK)
  have hF : Continuous (fun q : Q=>(fderiv ℝ A (ex q)).comp ((ContinuousLinearMap.id ℝ X).prod (K q))) :=
    ((hG.continuous_fderiv (by norm_num)).comp hEx).clm_comp hPres
  have hZ : Continuous (fun q : Q=>(innerSL ℝ q.2.2).comp (K q)) :=
    ((innerSL ℝ (E:=X)).continuous.comp continuous_snd.snd).clm_comp hK
  exact (toDual ℝ X).symm.continuous.comp
    ((hF.comp continuous_snd).add (continuous_fst.smul (hZ.comp continuous_snd)))

end
end ColdStartV13.V0808InitialNativePositionLagBorel

#assert_standard_axioms ColdStartV13.V0808InitialNativePositionLagBorel.continuous
#print axioms ColdStartV13.V0808InitialNativePositionLagBorel.continuous

#assert_standard_axioms ColdStartV13.V0808InitialNativePositionLagBorel.joint
#print axioms ColdStartV13.V0808InitialNativePositionLagBorel.joint

/-! Held-array position score on precisely the original E and the
original raw law's three-read. There is no hU assumption or independent
read law: the equality is pointwise on the actual observed array. -/
namespace ColdStartV13.V0808InitialSelectedHeldPosition
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace
open scoped Gradient
open ColdStartV13.VisitArrayConditioning (Space lift)
open ColdStartV13.VisitNativeAncestralDensity (State vol)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.GibbsCurvature (gibbs scaledPotential gibbs_probability scaled_integrable gibbs_integrable_of_mode)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitRootMomentumInverse (initialMomentumAt)
open ColdStartV13.VisitFullArrayChart (replaceRow positive_C2_density_of_chart)
open ColdStartV13.VisitReducedInitialRow (paddedRows paddedCoeff)
open ColdStartV13.VisitReducedArrayGainGeometry (reduced)
open ColdStartV13.VisitSubarrayCoordinates (spareCompletion)
open ColdStartV13.VisitSparePhysical (observedColumn precisionGain basis basis_adjoint)
open ColdStartV13.VisitOuterArithmetic (sampleLength)
open ColdStartV13.VisitChartContinuity (obs)
open ColdStartV13.VisitAmbientGainPDE (raw raw_jets)
open ColdStartV13.ComparisonPhysicalDraws (readBlock)
open ColdStartV13.FisherHeatPointwise (logDensity)
open ColdStartV13.V0808InitialRawPhase (rawRead)
open ColdStartV13.V0808InitialSourceScoreMatch (score)
open ColdStartV13.V0808ZeroClockProduct (momentum)
open ColdStartV13.V0808InitialFixedArrayPosition (held)
open ColdStartV13.V0808InitialNativePositionSplit (lag)
open private precisionGain_bounds from ColdStartV13.VisitSparePhysical
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "Q" => (X×(X×X))
open ColdStartV13.V0808InitialHEBRootProduct (rootOnly)

theorem actual (C : Data d) (H nw : ℕ) (g₁ g₂ : ℝ)
    {t p : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (hp : 10≤p)
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀y,0<k y) :
    let n := (paddedRows C.p H nw g₁ g₂).length
    let j := Fin.last n
    let R := lift (d:=d) (basis (0:Fin (n+1)))
    let b := observedColumn (spareCompletion (reduced (paddedCoeff C.p H nw g₁ g₂) rootOnly)) j (precisionGain p)
    let s := sampleLength (1/16) g₁ g₂
    let P := gibbs (scaledPotential C.U C.a)
    let J₀ := fun x=>-logDensity P 1 x
    ∀ E : State d (n+1)≃State d (n+1),
      (∀y,E y=replaceRow R (fun x z=>initialMomentumAt C.frame C.p1 ((2*t,x),z)) y) →
      let f := obs E (raw k b)
      ∃ D : X→X≃X, (∀x z,D x z=initialMomentumAt C.frame C.p1 ((2*t,x),z)) ∧
        Continuous (lag P D t s) ∧
        ∀ (Y : State d (n+1)) {B : ℝ}, 0<B →
          let y := E.symm Y
          let u := score k J₀ (rawRead b y)
          let r : Q := (y.1,(readBlock 0 y.2,momentum k (precisionGain p) (rawRead b y)))
          gradient (held P (1-t^2) (t • R.adjoint) f Y.2 (readBlock j Y.2) B) Y.1 =
            u+lag P D t s r := by
  intro n j R b s P J₀ E he f
  let : IsProbabilityMeasure P := gibbs_probability (scaled_integrable C.pars.1
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le C.hk)) C.hsc
      C.hU.continuous C.x₀ C.hmode))
  have hβ := (precisionGain_bounds hp).1
  have hθt : 0<1-t^2 := by
    nlinarith only [ht.1,ht.2,mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
  have hb : precisionGain p*b 0=s :=
    V0808InitialNativeRootAmplitude.root_native C.p H nw g₁ g₂ hp rootOnly (by simp [rootOnly])
  obtain ⟨D,θ,hEq,hLit,_,_,hD,hDi,hOn,hE,hEi⟩ :=
    V0808InitialPositionSelectedChart.actual C ht (0:Fin (n+1)) E he
  have hι : ∀x z,D x z=initialMomentumAt C.frame C.p1 ((2*t,x),z) := by
    intro x z
    exact (hEq x z).trans (hLit x z)
  obtain ⟨hG,hSplit⟩ := V0808InitialNativePositionSplit.actual P hθt k hk hkP hβ b 0 hb
    D hD hDi E hE hEi hOn
  obtain ⟨hf,hfp⟩ := raw_jets k hk hkP b
  let : (vol d (n+1)).IsAddHaarMeasure := by unfold vol; infer_instance
  obtain ⟨_,_,hFpos⟩ := positive_C2_density_of_chart (vol d (n+1)) E hE hEi (raw k b) hf hfp
  refine ⟨D,hι,V0808InitialNativePositionLagBorel.continuous P D t s
    (hD.of_le (by norm_num)) (hDi.of_le (by norm_num)) hG,?_⟩
  intro Y B hB y u r
  have hr : R.adjoint y.2=readBlock (0:Fin (n+1)) y.2 := by
    ext i
    change (lift (basis (0:Fin (n+1)))).adjoint y.2 i=(readBlock (0:Fin (n+1)) y.2) i
    rw [basis_adjoint]
    rfl
  have hOY : E y=Y := E.apply_symm_apply Y
  have hh := hSplit y
  rw [hOY,hr] at hh
  exact (V0808InitialFixedArrayPosition.actual P hθt (t • R.adjoint) f hFpos
    Y.2 (readBlock j Y.2) hB Y.1).trans hh

end
end ColdStartV13.V0808InitialSelectedHeldPosition
#assert_standard_axioms ColdStartV13.V0808InitialSelectedHeldPosition.actual
#print axioms ColdStartV13.V0808InitialSelectedHeldPosition.actual

/-! The exact squared difference of the upper held position score and the
already-chosen old score has the original three-read law and equals the
literal Bool.false Piola mark under the same probability experiment. -/
namespace ColdStartV13.V0808InitialHeldFalsePriceRead
open Set Filter MeasureTheory ProbabilityTheory WithLp
open scoped ENNReal Gradient
open ColdStartV13.VisitArrayConditioning (Space lift)
open ColdStartV13.VisitNativeAncestralDensity (State rawLaw)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.GibbsCurvature (gibbs scaledPotential)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitRootMomentumInverse (initialMomentumAt)
open ColdStartV13.VisitFullArrayChart (replaceRow)
open ColdStartV13.VisitReducedInitialRow (paddedRows paddedCoeff)
open ColdStartV13.VisitReducedArrayGainGeometry (reduced)
open ColdStartV13.VisitSubarrayCoordinates (spareCompletion)
open ColdStartV13.VisitSparePhysical (observedColumn precisionGain basis)
open ColdStartV13.VisitOuterArithmetic (sampleLength)
open ColdStartV13.VisitChartContinuity (obs)
open ColdStartV13.VisitAmbientGainPDE (raw)
open ColdStartV13.ComparisonPhysicalDraws (readBlock)
open ColdStartV13.FisherHeatPointwise (logDensity)
open ColdStartV13.V0808InitialRawPhase (rawRead)
open ColdStartV13.V0808InitialSourceScoreMatch (score)
open ColdStartV13.V0808ZeroClockProduct (momentum)
open ColdStartV13.V0808InitialHEBRootProduct (rootOnly pricedRead)
open ColdStartV13.V0808InitialFixedArrayPosition (held)
open ColdStartV13.V0808InitialThinFalsePrice (paid)
open ColdStartV13.V0808InitialNativePositionSplit (lag)
open ColdStartV13.VisitController (Edge)
open ColdStartV13.ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment)
open ColdStartV13.VisitObservedPhaseWhite (momentumObservedLaw)
open ColdStartV13.RelativeDeBruijn (densityLaw)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "Q" => (X×(X×X))

theorem actual (C : Data d) (depth : ℕ) {ξ : ℝ} (hξ : 0<ξ)
    (hist : ℕ→ℝ×ℝ) (step H nw time : ℕ) (g₁ g₂ : ℝ)
    (paths : Fin nw→List (Edge C.p)) (hpaths : Function.Injective paths)
    {t p : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (hp : 10≤p)
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀y,0<k y) :
    let Λ := phaseLaw C.frame depth ξ hist (step+1)
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame depth ξ hist (step+1)).1
    let β := precisionGain p
    let ρ := momentumObservedLaw Λ β (√(1-β^2))
    let n := (paddedRows C.p H nw g₁ g₂).length
    let j := Fin.last n
    let R := lift (d:=d) (basis (0:Fin (n+1)))
    let b := observedColumn (spareCompletion (reduced (paddedCoeff C.p H nw g₁ g₂) rootOnly)) j β
    let s := sampleLength (1/16) g₁ g₂
    let P := gibbs (scaledPotential C.U C.a)
    let J₀ := fun x=>-logDensity P 1 x
    ρ.map (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) k →
    ∀ E : State d (n+1)≃State d (n+1),
      (∀y,E y=replaceRow R (fun x z=>initialMomentumAt C.frame C.p1 ((2*t,x),z)) y) →
      let Γ := (rawLaw C.frame depth ξ hist step H nw time g₁ g₂ paths rootOnly p).map E
      let L : Q→X := fun q=>paid C t s q.1 q.2.1 q.2.2
      let old := fun Y=>score k J₀ (rawRead b (E.symm Y))
      let f := obs E (raw k b)
      let Z := momentum k β ∘ (rawRead b ∘ E.symm)
      let r := fun Y : State d (n+1)=>((E.symm Y).1,(readBlock 0 (E.symm Y).2,Z Y))
      Measurable L ∧ ∀ B : State d (n+1)→ℝ, (∀ᵐ Y ∂Γ,0<B Y) →
        let U := fun Y : State d (n+1)=>
          gradient (held P (1-t^2) (t • R.adjoint) f Y.2 (readBlock j Y.2) (B Y)) Y.1
        (∀ᵐ Y ∂Γ,U Y=old Y+L (r Y)) ∧
        (∫⁻ Y, ENNReal.ofReal (‖U Y-old Y‖^2) ∂Γ) =
          pricedRead (grid:=C.p) H Λ s p (fun q=>ENNReal.ofReal (‖L q‖^2)) := by
  intro Λ β ρ n j R b s P J₀ hK E he Γ L old f Z r
  obtain ⟨D,dLit,hCont,hHeld⟩ := V0808InitialSelectedHeldPosition.actual C H nw g₁ g₂ ht hp k hk hkP E he
  obtain ⟨D',θ,hEq,hLit,hB₀,hDet,hd,hi,_,hE,hEi⟩ :=
    V0808InitialPositionSelectedChart.actual C ht (0:Fin (n+1)) E he
  have heq : D=D' := by
    funext x
    apply Equiv.ext
    intro z
    exact (dLit x z).trans ((hEq x z).trans (hLit x z)).symm
  subst D'
  have hL : lag P D t s=L := by
    funext q
    exact V0808InitialThinFalsePrice.actual C ht D hd (hi.differentiable (by norm_num)) hB₀ θ hEq hDet s q.1 q.2.1 q.2.2
  have mL : Measurable L := hL ▸ hCont.measurable
  refine ⟨mL,?_⟩
  intro B hB U
  have hEqU : ∀ᵐ Y ∂Γ,U Y=old Y+L (r Y) := by
    filter_upwards [hB] with Y hY
    rw [←hL]
    dsimp only [U,old,r,Z,f,P,R,j,b,s,J₀,β,n,Function.comp_apply]
    exact hHeld Y hY
  refine ⟨hEqU,?_⟩
  calc
    _ = ∫⁻Y, ENNReal.ofReal (‖L (r Y)‖^2) ∂Γ := by
      apply lintegral_congr_ae
      filter_upwards [hEqU] with Y hy
      rw [hy,add_sub_cancel_left]
    _ = _ := V0808InitialHEBReadEquality.actual C.frame depth hξ hist step H nw time C.p1
      g₁ g₂ paths hpaths hp k hk hkP hK E hE.continuous hEi.continuous
      (fun q=>ENNReal.ofReal (‖L q‖^2)) ((mL.norm.pow_const 2).ennreal_ofReal)

end
end ColdStartV13.V0808InitialHeldFalsePriceRead
#assert_standard_axioms ColdStartV13.V0808InitialHeldFalsePriceRead.actual
#print axioms ColdStartV13.V0808InitialHeldFalsePriceRead.actual

