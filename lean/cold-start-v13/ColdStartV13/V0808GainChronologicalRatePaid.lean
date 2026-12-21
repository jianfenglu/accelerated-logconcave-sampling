import ColdStartV13.V0808GainChronologicalRateGeometry
import ColdStartV13.V0808GainChronologicalFullRateSplit
import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainChronologicalPaidError
import ColdStartV13.V0808GainChronologicalLeadingProduct
import ColdStartV13.V0808GainChronologicalLeadingAll
import ColdStartV13.V0808GainChronologicalBookFrame
import ColdStartV13.V0808GainChronologicalPayIntegrable
import ColdStartV13.V0808GainChronologicalLengthB2
import ColdStartV13.V0808GainChronologicalUniformRate
import ColdStartV13.V0808InitialHeldOldFisherCanonical

/-! The original non-star chart's length and angular rates are paid
on their respective laws. Start with literal *pointwise* signed
derivatives, take the state means, then the precision bracket.
There is no conditional hypothesis on a signed rate bound. -/
namespace ColdStartV13.V0808GainChronologicalRatePaid
open Set Filter MeasureTheory ProbabilityTheory InformationTheory ContinuousLinearMap
open VisitArrayConditioning VisitNativeAncestralDensity
open ClockScheduledHstarPrice (Data)
open ClockScheduledRetainedColumn (Reduction Total bare)
open VisitStackAuxiliaryFullLabels (M size)
open VisitActualTraceSlots (physicalCount)
open VisitNativeTraceRead (atom peek)
open VisitStackAuxiliaryFixedLengthObservedLaw (observed take)
open VisitStackAuxiliaryFixedLengthColumn (column)
open VisitStackAuxiliaryFixedLengthOmegaWPhysical (displacement)
open VisitCoefficientSplitArray (keep)
open VisitCoefficientWeightedTable (weighted)
open VisitActualPathHessianPrice (pathRadius pathRead)
open VisitTranslatedReferenceHessian (center)
open VisitTerminalCharts (clip clip_eq)
open VisitSparePhysical (precisionGain)
open V0808PaidGainHessian (prior)
open V0808GainMaximumReadback (Path t₀ Kpath rowZ)
open V0808GainChronologicalAngle (coefficient)
open V0808GainChronologicalCurvature (scalePath)
open V0808GainAllChartBook (height Material)
open V0808GainB2SelectedAv (oldLikelihood)
open V0808GainChronologicalSideFrames (testedVector radial)
open V0808GainChronologicalMixedMarks (direction)
open V0808GainChronologicalMixedWindowRead (payOne payTwo)
open V0808GainChronologicalFullRateSplit (payment curvature)
open V0808GainChronologicalWindowData (mixed)
open V0808GainChronologicalDirectObserved (native)
open V0808GainChronologicalDirectAbsolute (direct)
open V0808GainChronologicalPaidError (cost)
open V0808UniformGainColumn (scaledReduction uniformDirection)
open V0808GainAvTail (bill)
open VisitLengthDensity (law hi)
open ClockSurvivalTablePrice (survivalMeasure survivalMeasure_mass_le_one)
open OuterTableColumns (bracketMeasure)
open ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment)
open V0808InitialHeldOldFisherCanonical (fisher)
open V0106PrefixReceiver (Hist n theta T)
open scoped ContDiff ENNReal BigOperators
noncomputable section
set_option maxHeartbeats 2300000
variable {d : ℕ}
local notation "X" => Space d
local notation "S" C:max => State d (M (Data.p C) (Data.H C-1))
local notation "Y" C:max => ArraySpace (Total (Data.p C) (Data.H C)+1) d
local notation "sp" C:max => Fin.last (physicalCount (Data.p C) (Data.H C-1)+size (Data.p C) (Data.H C-1))
local notation "T2" => ℝ×ℝ

/-- Integrate a literal signed pointwise split, recovering integrability
of the direct term without any independent assumption at a fixed s,p. -/
private theorem state_join {U : Type*} [MeasurableSpace U] (μ : Measure U) (τ : ℝ)
    (F W D Q : U→ℝ) (iF : Integrable F μ) (iW : Integrable W μ) (iQ : Integrable Q μ)
    (h : ∀y,F y=W y+D y+Q y) :
    τ*((∫y,F y ∂μ)-(∫y,W y ∂μ))=(∫y,τ*D y ∂μ)+τ*(∫y,Q y ∂μ) := by
  have iD : Integrable D μ := ((iF.sub iW).sub iQ).congr
    (ae_of_all _ (fun y=>by change F y-W y-Q y=D y;rw [h];ring))
  have hEq : (∫y,F y ∂μ)=((∫y,W y ∂μ)+(∫y,D y ∂μ))+(∫y,Q y ∂μ) := by
    calc
      _ = ∫y,(W+D) y+Q y ∂μ := integral_congr_ae (ae_of_all _ h)
      _ = (∫y,(W+D) y ∂μ)+(∫y,Q y ∂μ) := integral_add (iW.add iD) iQ
      _ = _ := congrArg (fun z=>z+(∫y,Q y ∂μ)) (integral_add iW iD)
  rw [integral_const_mul,hEq]
  ring

private def lead (C : Data d) (r : Path C) (hist : Hist) (step : ℕ) (ζ : Reduction C.p C.H)
    (E : S C≃S C) (c : Fin (M C.p (n C))→ℝ) (g : Geometry C r E c) (q : T2) : ℝ :=
  let Λ := phaseLaw C.frame (n C) (theta C) hist (step+1)
  let _ : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame (n C) (theta C) hist (step+1)).1
  let s := clip (1/16) q.1
  let p := max 10 q.2
  let b := column (height C ▸ ζ : Reduction C.p (n C+1)) s p
  let k := oldLikelihood C (n C) (theta C) hist step p
  ∫y,curvature C g.radPos (lift (d:=d) c).adjoint E k b p y ∂observed Λ ζ s p (height C) E

private theorem fixed (C : Data d) (r : Path C) (hist : Hist) (step : ℕ) (ζ : Reduction C.p C.H)
    (u : ℝ→Fin (Total C.p (n C+1))→ℝ)
    (E : S C≃S C) (c : Fin (M C.p (n C))→ℝ) (g : Geometry C r E c)
    (pFrame : VisitStackThirdCalculus.PricedThird E) (iFrame : VisitStackPriceCalculus.Priced E.symm)
    {s p κ : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p)
    (hκ : (∑i,c i*(precisionGain p*direction (height C ▸ ζ : Reduction C.p (n C+1))
      (u s) s p i))=κ) (ν : Measure X) [IsProbabilityMeasure ν] :
    let Λ := phaseLaw C.frame (n C) (theta C) hist (step+1)
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame (n C) (theta C) hist (step+1)).1
    klDiv Λ (ν.prod (stdGaussian X))≠⊤ →
    let k := oldLikelihood C (n C) (theta C) hist step p
    let ζ₀ := (height C ▸ ζ : Reduction C.p (n C+1))
    let Γ := observed Λ ζ s p (height C) E
    ∀ F : S C→ℝ, Integrable F Γ →
    (∀y,F y=payment C ζ₀ (u s) s p _ g.radPos E c
      (radial C).toContinuousLinearMap (radial C).symm.toContinuousLinearMap k y) →
    t₀ C r*((∫y,F y ∂Γ)-κ*lead C r hist step ζ E c g (s,p))=
      mixed C r hist step ζ u E c (s,p)+direct C r hist step ζ u E c g.radPos (s,p) := by
  intro Λ hKL k ζ₀ Γ F iF hF
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame (n C) (theta C) hist (step+1)).1
  let D := (lift (d:=d) c).adjoint
  let b := column ζ₀ s p
  let w := direction ζ₀ (u s) s p
  let rad := pathRadius (C.w r.start r.clock r.row).d
  let W := curvature C g.radPos D E k b p
  let P := native C D E rad g.radPos 1 (testedVector C (u s)) b k p
  let B₁ := payOne (prior C) (rad^2) D E (sp C) k b w p
  let B₂ := payTwo (prior C) (rad^2) D E (radial C).toContinuousLinearMap
    (radial C).symm.toContinuousLinearMap (sp C) k b w p
  have hξ : 0<theta C := (VisitPostChartClockRank.parameters C.hA (zero_le_one.trans C.hk) C.hku).2.1
  have hk := (V0808CanonicalOldLikelihood.actual C.frame (n C) hξ hist step).2
  have iW : Integrable W Γ :=
    V0808GainChronologicalLeadingProduct.square_state (h:=n C) (s:=s) (p:=p) (r:=rad)
      C (height C) Λ ν hKL ζ hs hp g.radPos g.radBound E g.smooth.continuous g.inverse.continuous
      D (oldLikelihood C (n C) (theta C) hist step) hk
  have iBill := V0808GainChronologicalPayIntegrable.actual (h:=n C) (s:=s) (p:=p) (r:=rad^2)
    C (height C) hist step hξ ζ (u s) hs hp (sq_pos_of_pos g.radPos) D E pFrame iFrame g.inverse
  have i₁ : Integrable B₁ Γ := iBill.1
  have i₂ : Integrable B₂ Γ := iBill.2
  have hPay (y : S C) : F y=κ*W y+P y+(B₁ y+B₂ y) := by
    rw [hF]
    unfold payment
    dsimp only [W,P,B₁,B₂,w,b,D,rad]
    rw [hκ]
  have h := state_join Γ (t₀ C r) F (fun y=>κ*W y) P (fun y=>B₁ y+B₂ y)
      iF (iW.const_mul κ) (i₁.add i₂) hPay
  have hCoeff : (∫y,κ*W y ∂Γ)=κ*(∫y,W y ∂Γ) := integral_const_mul _ _
  rw [hCoeff] at h
  have hLead : lead C r hist step ζ E c g (s,p)=∫y,W y ∂Γ := by
    simp only [lead,W,D,Γ,k,ζ₀,b,Λ,clip_eq hs,max_eq_right hp]
  have hMixed : mixed C r hist step ζ u E c (s,p)=t₀ C r*(∫y,B₁ y+B₂ y ∂Γ) := by
    simp only [mixed,B₁,B₂,D,Γ,k,ζ₀,b,w,rad,Λ,theta,clip_eq hs,max_eq_right hp]
  have hDirect : direct C r hist step ζ u E c g.radPos (s,p)=∫y,t₀ C r*P y ∂Γ := by
    simp only [direct,Γ,clip_eq hs,max_eq_right hp]
    apply integral_congr_ae
    exact ae_of_all _ (fun y=>(V0808GainChronologicalFullRateSplit.clock C g.radPos D E
      (t₀ C r) (testedVector C (u s)) b k p y).symm)
  rw [hLead,hMixed,hDirect,h,add_comm]

open V0808StarCompactGainInputs (allowed allowed_eq)
open VisitMatrixEntropyEndpoints (dimension)
private theorem dimension_price (C : Data d) (hd : 0<d) :
    Real.log (dimension (Fin d))≤(C.L:ℝ) := by
  have hd₁ : (0:ℝ)<d := by exact_mod_cast hd
  have hc : (d:ℝ)≤(C.k:ℝ)^(C.k^2) := by
    exact (le_max_left _ _).trans ((le_max_left _ _).trans
      (Precision.selected_fit C.A (Precision.size d C.eps)).2)
  have hA : (1:ℝ)≤C.A := by exact_mod_cast (show 1≤C.A from by have := C.hA; omega)
  have hLog2 : Real.log 2≤1 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : 0<(2:ℝ))]
  have hs : 0≤(C.s:ℝ) := Nat.cast_nonneg _
  have hLogK : Real.log (C.k:ℝ)≤(C.s:ℝ)*C.A := by
    change Real.log (((2:ℕ)^C.s:ℕ):ℝ)≤_
    rw [Nat.cast_pow,Real.log_pow]
    exact mul_le_mul_of_nonneg_left (hLog2.trans hA) hs
  unfold dimension
  rw [Fintype.card_fin]
  calc
    _≤Real.log ((C.k:ℝ)^(C.k^2)) := Real.log_le_log hd₁ hc
    _=((C.k^2:ℕ):ℝ)*Real.log (C.k:ℝ) := Real.log_pow _ _
    _≤((C.k^2:ℕ):ℝ)*((C.s:ℝ)*C.A) := mul_le_mul_of_nonneg_left hLogK (Nat.cast_nonneg _)
    _=(C.L:ℝ) := by unfold Data.L Precision.bits;push_cast;ring

/-- The common dimension-independent constants are the actual witnesses
of the chronological mixed/direct proof. -/
def K : ℕ := Classical.choose V0808GainChronologicalPaidError.paid
def Amin : ℕ := Classical.choose (Classical.choose_spec V0808GainChronologicalPaidError.paid)

private theorem adj_inv (C : Data d) :
    (radial (h:=n C) C).toContinuousLinearMap.adjoint.comp (radial C).symm.toContinuousLinearMap=
      ContinuousLinearMap.id ℝ (ArraySpace (M C.p (n C)) d) := by
  let R := radial (h:=n C) C
  have h : R.symm.toContinuousLinearMap.comp R.toContinuousLinearMap=
      ContinuousLinearMap.id ℝ (ArraySpace (M C.p (n C)) d) := by
    apply ContinuousLinearMap.ext
    intro z
    exact R.symm_apply_apply z
  have ha := congrArg (fun L : ArraySpace (M C.p (n C)) d→L[ℝ]ArraySpace (M C.p (n C)) d=>L.adjoint) h
  rw [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_id] at ha
  have hu : R.symm.toContinuousLinearMap.adjoint=R.symm.toContinuousLinearMap :=
    VisitPhysicalDiagonalMark.undo_adjoint (V0808GainB2WholeTable.Radius.physicalRadius C.q)
      (fun i=>(V0808GainB2WholeTable.Radius.bounds C.frame i).1.ne')
  rw [hu] at ha
  exact ha

private theorem cast_scale {p h h' : ℕ} (H : h=h') (ζ : Reduction p h) (θ : Icc (0:ℝ) 1) :
    (H ▸ scaledReduction ζ θ : Reduction p h')=scaledReduction (H ▸ ζ : Reduction p h') θ :=
  geometry_cast_scale H ζ θ

private theorem uniform_at (C : Data d) (r : Path C) (θ : ℝ) :
    scalePath C r θ={r with red:=scaledReduction r.red (allowed θ)} :=
  geometry_uniform_at C r θ

def lengthRate (C : Data d) (r : Path C) (hist : Hist) (step : ℕ)
    (E : S C≃S C) (c : Fin (M C.p (n C))→ℝ) (q : T2) : ℝ :=
  let Λ := phaseLaw C.frame (n C) (theta C) hist (step+1)
  let _ : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame (n C) (theta C) hist (step+1)).1
  let rad := pathRadius (C.w r.start r.clock r.row).d
  let k := oldLikelihood C (n C) (theta C) hist step q.2
  let ζ := (height C ▸ r.red : Reduction C.p (n C+1))
  ∫y,V0808GainChronologicalLengthRate.fullRate ζ q.2 q.1 E k (prior C) (rad^2) (lift c).adjoint y
    ∂observed Λ r.red q.1 q.2 (height C) E

def angleRate (C : Data d) (r : Path C) (hist : Hist) (step : ℕ)
    (E : S C≃S C) (c : Fin (M C.p (n C))→ℝ) (ϑ : ℝ) (q : T2) : ℝ :=
  let Λ := phaseLaw C.frame (n C) (theta C) hist (step+1)
  let _ : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame (n C) (theta C) hist (step+1)).1
  let rad := pathRadius (C.w r.start r.clock r.row).d
  let k := oldLikelihood C (n C) (theta C) hist step q.2
  let ζ := (height C ▸ r.red : Reduction C.p (n C+1))
  ∫y,V0808GainChronologicalUniformRate.fullRate ζ q.1 q.2 ϑ E k (prior C) (rad^2) (lift c).adjoint y
    ∂observed Λ (scaledReduction r.red (allowed ϑ)) q.1 q.2 (height C) E

private theorem observed_cast (C : Data d) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ζ : Reduction C.p C.H) (s p : ℝ) (E : S C≃S C) :
    observed Λ (height C ▸ ζ : Reduction C.p (n C+1)) s p (rfl : n C+1=n C+1) E =
      observed Λ ζ s p (height C) E := by
  have back {m n' : ℕ} (e : m=n') (z : Reduction C.p m) :
      (e.symm ▸ (e ▸ z : Reduction C.p n') : Reduction C.p m)=z := by
    cases e
    rfl
  have h := V0808GainStarHeightCast.observed_eq (height C) Λ
    (height C ▸ ζ : Reduction C.p (n C+1)) s p E
  rw [back (height C) ζ] at h
  exact h.symm

theorem frames (C : Data d) (r : Path C) (hStar : r.row≠some none)
    (E : S C≃S C) (c : Fin (M C.p (n C))→ℝ) (g : Geometry C r E c) :
    VisitStackThirdCalculus.PricedThird E ∧ VisitStackPriceCalculus.Priced E.symm := by
  obtain ⟨_,_,_,_,_,_,_,_,hE,hI,_,_,_⟩ :=
    V0808GainChronologicalBookFrame.actual C r.start r.clock r.row hStar E c g.mat
  exact ⟨hE,hI⟩

private theorem length_fixed (C : Data d) (r : Path C) (hStar : r.row≠some none)
    (hist : Hist) (step : ℕ) (hd : 0<d) (ν : Measure X) [IsProbabilityMeasure ν]
    (E : S C≃S C) (c : Fin (M C.p (n C))→ℝ) (g : Geometry C r E c)
    {s p : ℝ} (hs : s∈Ioo (0:ℝ) (1/16)) (hp : 10≤p) :
    let Λ := phaseLaw C.frame (n C) (theta C) hist (step+1)
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame (n C) (theta C) hist (step+1)).1
    klDiv Λ (ν.prod (stdGaussian X))≠⊤ →
    let ζ := (height C ▸ r.red : Reduction C.p (n C+1))
    let u := fun _ : ℝ=>bare C.p (n C+1) ζ
    t₀ C r*(lengthRate C r hist step E c (s,p)-(t₀ C r+coefficient C r)*lead C r hist step r.red E c g (s,p))=
      mixed C r hist step r.red u E c (s,p)+direct C r hist step r.red u E c g.radPos (s,p) := by
  intro Λ hKL ζ u
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame (n C) (theta C) hist (step+1)).1
  let k := oldLikelihood C (n C) (theta C) hist step p
  let rad := pathRadius (C.w r.start r.clock r.row).d
  obtain ⟨hE,hI⟩ := frames C r hStar E c g
  have hξ : 0<theta C := (VisitPostChartClockRank.parameters C.hA (zero_le_one.trans C.hk) C.hku).2.1
  have hκ := (V0808GainChronologicalLeadingAll.actual C hd r hStar E c g.mat g.coef ζ s hp).1
  have hi := (V0808GainChronologicalLengthRate.actual C hξ hist step ζ hp hs (sq_pos_of_pos g.radPos)
    E hE hI g.inverse g.pos g.spare g.shift (lift c).adjoint (read_spare C r g)).2
  rw [observed_cast C Λ r.red s p E] at hi
  obtain ⟨hKC,hKP,_⟩ := (V0808CanonicalOldLikelihood.actual C.frame (n C) hξ hist step).2 p hp
  exact fixed C r hist step r.red u E c g hE hI ⟨hs.1.le,hs.2.le⟩ hp hκ ν hKL
    (V0808GainChronologicalLengthRate.fullRate ζ p s E k (prior C) (rad^2) (lift c).adjoint) hi
    (V0808GainChronologicalFullRateSplit.length C ζ ⟨hs.1.le,hs.2.le⟩ hp g.radPos g.radBound E c
      g.smooth g.inverse g.pos g.spare g.shift (read_spare C r g) _ _ (adj_inv C) k hKC hKP)

private theorem angle_fixed (C : Data d) (r : Path C) (hStar : r.row≠some none)
    (hist : Hist) (step : ℕ) (hd : 0<d) (ν : Measure X) [IsProbabilityMeasure ν]
    (E : S C≃S C) (c : Fin (M C.p (n C))→ℝ) (g : Geometry C r E c)
    {s p ϑ : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p) (hϑ : ϑ∈Ioo (0:ℝ) 1) :
    let Λ := phaseLaw C.frame (n C) (theta C) hist (step+1)
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame (n C) (theta C) hist (step+1)).1
    klDiv Λ (ν.prod (stdGaussian X))≠⊤ →
    let ζ := (height C ▸ r.red : Reduction C.p (n C+1))
    let ζ' := scaledReduction r.red (allowed ϑ)
    let u := uniformDirection ζ
    t₀ C r*(angleRate C r hist step E c ϑ (s,p)-(s*coefficient C r)*lead C r hist step ζ' E c g (s,p))=
      mixed C r hist step ζ' u E c (s,p)+direct C r hist step ζ' u E c g.radPos (s,p) := by
  intro Λ hKL ζ ζ' u
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame (n C) (theta C) hist (step+1)).1
  let k := oldLikelihood C (n C) (theta C) hist step p
  let rad := pathRadius (C.w r.start r.clock r.row).d
  obtain ⟨hE,hI⟩ := frames C r hStar E c g
  have hξ : 0<theta C := (VisitPostChartClockRank.parameters C.hA (zero_le_one.trans C.hk) C.hku).2.1
  have hC : (height C ▸ ζ' : Reduction C.p (n C+1))=scaledReduction ζ (allowed ϑ) :=
    cast_scale (height C) r.red (allowed ϑ)
  have hA : allowed ϑ=(⟨ϑ,⟨hϑ.1.le,hϑ.2.le⟩⟩ : Icc (0:ℝ) 1) :=
    Subtype.ext (allowed_eq ⟨hϑ.1.le,hϑ.2.le⟩)
  have hκ := (V0808GainChronologicalLeadingAll.actual C hd r hStar E c g.mat g.coef
    (height C ▸ ζ' : Reduction C.p (n C+1)) s hp).2
  have hi := (V0808GainChronologicalUniformRate.actual C hξ hist step ζ hs hp hϑ (sq_pos_of_pos g.radPos)
    E hE hI g.inverse g.pos g.spare g.shift (lift c).adjoint (read_spare C r g)).2
  rw [←hC,observed_cast C Λ ζ' s p E] at hi
  obtain ⟨hKC,hKP,_⟩ := (V0808CanonicalOldLikelihood.actual C.frame (n C) hξ hist step).2 p hp
  refine fixed C r hist step ζ' u E c g hE hI hs hp hκ ν hKL
    (V0808GainChronologicalUniformRate.fullRate ζ s p ϑ E k (prior C) (rad^2) (lift c).adjoint) hi ?_
  intro y
  rw [hC,hA]
  exact V0808GainChronologicalFullRateSplit.uniform C ζ hs hp ⟨hϑ.1.le,hϑ.2.le⟩ g.radPos
    g.radBound E c g.smooth g.inverse g.pos g.spare g.shift (read_spare C r g) _ _ (adj_inv C) k hKC hKP y

/-- Length-slice integration on the original Ω law and the original
precision bracket, with its own paid error function. -/
theorem length (C : Data d) (hA : Amin≤C.A) (hd : 0<d)
    (r : Path C) (hStar : r.row≠some none) (hτ : 0<t₀ C r)
    (hist : Hist) (step : ℕ) (ν : Measure X) [IsProbabilityMeasure ν]
    (E : S C≃S C) (c : Fin (M C.p (n C))→ℝ) (g : Geometry C r E c) :
    let Λ := phaseLaw C.frame (n C) (theta C) hist (step+1)
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame (n C) (theta C) hist (step+1)).1
    klDiv Λ (ν.prod (stdGaussian X))≠⊤ →
    let μ := survivalMeasure d (step+1)
    let ρ := bracketMeasure C.L
    let R := lengthRate C r hist step E c
    let P := cost K C*√C.a*(bill C step Λ ν (fisher C (n C) (theta C) hist step)).toReal
    ∃ err : ℝ→ℝ,Integrable R (μ.prod ρ) ∧ Integrable err μ ∧
      (∀ᵐ s ∂μ,(∫p,R (s,p) ∂ρ)=(t₀ C r+coefficient C r)*Kpath C Λ r s+err s) ∧
      t₀ C r*(∫s,|err s| ∂μ)≤P := by
  intro Λ hKL μ ρ R P
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame (n C) (theta C) hist (step+1)).1
  let : IsFiniteMeasure μ := ⟨(survivalMeasure_mass_le_one d (step+1)).trans_lt (by norm_num)⟩
  let : SFinite ρ := by unfold ρ bracketMeasure;infer_instance
  let ζ := (height C ▸ r.red : Reduction C.p (n C+1))
  let u := fun _ : ℝ=>bare C.p (n C+1) ζ
  let L := lead C r hist step r.red E c g
  let Q := mixed C r hist step r.red u E c
  let D := direct C r hist step r.red u E c g.radPos
  let U := fun q=> (t₀ C r+coefficient C r)*L q
  have hd' : 0<dimension (Fin d) := by
    unfold dimension
    rw [Fintype.card_fin]
    exact_mod_cast hd
  have hM := (Classical.choose_spec (Classical.choose_spec V0808GainChronologicalPaidError.paid))
    C hA r hStar hist step ν r.red u (fun _=>measurable_const)
      (fun _ _=>V0808GainChronologicalLengthB2.length_mass C ζ) hd' (dimension_price C hd)
      E c g.mat g.smooth g.inverse g.pos g.spare g.shift g.coef g.radius g.radPos g.radBound g.cent g.displ
      μ (survivalMeasure_mass_le_one d (step+1)) (Or.inl rfl) hKL
  have hM' : Integrable Q (μ.prod ρ) ∧ Integrable D (μ.prod ρ) ∧
      (∫z,|Q z| ∂μ.prod ρ)+(∫z,|D z| ∂μ.prod ρ)≤P := hM
  have hSupp : ∀ᵐ s ∂μ,s∈Ioo (0:ℝ) (1/16) :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioo)
  have hSupp' : ∀ᵐ s ∂μ,s∈Icc (0:ℝ) (1/16) := hSupp.mono (fun _ h=>⟨h.1.le,h.2.le⟩)
  obtain ⟨_,iL,hL⟩ := V0808GainChronologicalLeadingProduct.actual C r hist step ν r.red E c
    g.smooth g.inverse g.pos g.spare g.shift g.coef g.radPos g.radBound g.cent μ hSupp' hKL
  have iU : Integrable U (μ.prod ρ) := iL.const_mul _
  have hS : ∀ᵐ q : T2 ∂μ.prod ρ,q.1∈Ioo (0:ℝ) (1/16) := Measure.quasiMeasurePreserving_fst.ae hSupp
  have hP : ∀ᵐ q : T2 ∂μ.prod ρ,10≤q.2 := Measure.quasiMeasurePreserving_snd.ae
    ((VisitCoefficientOmegaResidual.supportP C).mono (fun _ h=>h.1.le))
  have hExact : ∀ᵐ q ∂μ.prod ρ,t₀ C r*(R q-U q)=Q q+D q := by
    filter_upwards [hS,hP] with q hq hp
    exact length_fixed C r hStar hist step hd ν E c g hq hp hKL
  obtain ⟨iR,iErr,hSplit,hPay,_⟩ := V0808GainChronologicalPaidError.join μ ρ hτ R U Q D iU hM' hExact
  refine ⟨fun s=>∫p,(t₀ C r)⁻¹*(Q (s,p)+D (s,p)) ∂ρ,iR,iErr,?_ ,hPay⟩
  filter_upwards [hSplit,hL] with s hSplit hL
  rw [hSplit,show (∫p,U (s,p) ∂ρ)=(t₀ C r+coefficient C r)*(∫p,L (s,p) ∂ρ) from integral_const_mul _ _]
  change (∫p,L (s,p) ∂ρ)=Kpath C Λ r s at hL
  rw [hL]

private theorem u_borel (C : Data d) (ζ : Reduction C.p (n C+1)) (i : Fin (Total C.p (n C+1))) :
    Measurable (fun s : ℝ=>uniformDirection ζ s i) := by
  refine Fin.cases ?_ (fun j=>?_) i
  · simp only [uniformDirection,Fin.cases_zero];exact measurable_const
  · refine Fin.addCases (fun a=>?_) (fun b=>?_) j
    · simpa only [uniformDirection,Fin.cases_succ,Fin.addCases_left,id_eq] using
        (measurable_id.mul_const (ClockScheduledRetainedColumn.reduced C.p (n C+1) ζ a))
    · simp only [uniformDirection,Fin.cases_succ,Fin.addCases_right];exact measurable_const

private theorem u_mass (C : Data d) (ζ : Reduction C.p (n C+1)) {s : ℝ}
    (hs : s∈Icc (0:ℝ) (1/16)) :
    (∑i,(testedVector C (uniformDirection ζ s) i)^2)≤4 := by
  have hTest : testedVector C (uniformDirection ζ s)=V0808GainUniformPhysicalTangent.test ζ s := rfl
  rw [hTest]
  exact (V0808GainUniformPhysicalTangent.test_mass C.p1 ζ s).trans (by
    nlinarith only [hs.1,hs.2,mul_nonneg hs.1 (sub_nonneg.mpr hs.2)])

/-- The rate is paid before the original precision average, on the
genuine sampled-length law at each interior angular point. The
unclocked full rate is integrable on its original product slice. -/
theorem angle (C : Data d) (hA : Amin≤C.A) (hd : 0<d)
    (r : Path C) (hStar : r.row≠some none) (hτ : 0<t₀ C r)
    (hist : Hist) (step : ℕ) (ν : Measure X) [IsProbabilityMeasure ν]
    (E : S C≃S C) (c : Fin (M C.p (n C))→ℝ) (g : Geometry C r E c)
    {ϑ : ℝ} (hϑ : ϑ∈Ioo (0:ℝ) 1) :
    let Λ := phaseLaw C.frame (n C) (theta C) hist (step+1)
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame (n C) (theta C) hist (step+1)).1
    klDiv Λ (ν.prod (stdGaussian X))≠⊤ →
    let μ := law d (step+1)
    let ρ := bracketMeasure C.L
    let R := angleRate C r hist step E c ϑ
    let P := cost K C*√C.a*(bill C step Λ ν (fisher C (n C) (theta C) hist step)).toReal
    ∃ err : ℝ→ℝ, Integrable R (μ.prod ρ) ∧ Integrable err μ ∧
      (∀ᵐ s ∂μ,(∫p,R (s,p) ∂ρ)=s*coefficient C r*Kpath C Λ (scalePath C r ϑ) s+err s) ∧
      t₀ C r*(∫s,|err s| ∂μ)≤P ∧
      (∫z,|R z| ∂μ.prod ρ)≤P/(t₀ C r)+|coefficient C r| * uniformCurvatureCap C Λ ν := by
  intro Λ hKL μ ρ R P
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame (n C) (theta C) hist (step+1)).1
  let : IsProbabilityMeasure μ := by unfold μ;infer_instance
  let : SFinite ρ := by unfold ρ bracketMeasure;infer_instance
  let ζ := (height C ▸ r.red : Reduction C.p (n C+1))
  let ζ' := scaledReduction r.red (allowed ϑ)
  let u := uniformDirection ζ
  let L := lead C r hist step ζ' E c g
  let Q := mixed C r hist step ζ' u E c
  let D := direct C r hist step ζ' u E c g.radPos
  let δ := coefficient C r
  let U := fun q : T2=> (q.1*δ)*L q
  have hd' : 0<dimension (Fin d) := by
    unfold dimension
    rw [Fintype.card_fin]
    exact_mod_cast hd
  have hM := (Classical.choose_spec (Classical.choose_spec V0808GainChronologicalPaidError.paid))
    C hA r hStar hist step ν ζ' u (u_borel C ζ) (fun _ hs=>u_mass C ζ hs) hd' (dimension_price C hd)
      E c g.mat g.smooth g.inverse g.pos g.spare g.shift g.coef g.radius g.radPos g.radBound g.cent g.displ
      μ measure_univ.le (Or.inr rfl) hKL
  have hM' : Integrable Q (μ.prod ρ) ∧ Integrable D (μ.prod ρ) ∧
      (∫z,|Q z| ∂μ.prod ρ)+(∫z,|D z| ∂μ.prod ρ)≤P := hM
  have hSupp : ∀ᵐ s ∂μ,s∈Icc (0:ℝ) (1/16) := VisitPathLengthFTC.support d (step+1)
  obtain ⟨_,iL,hL⟩ := V0808GainChronologicalLeadingProduct.actual C r hist step ν ζ' E c
    g.smooth g.inverse g.pos g.spare g.shift g.coef g.radPos g.radBound g.cent μ hSupp hKL
  have hS : ∀ᵐ q : T2 ∂μ.prod ρ,q.1∈Icc (0:ℝ) (1/16) := Measure.quasiMeasurePreserving_fst.ae hSupp
  have hP : ∀ᵐ q : T2 ∂μ.prod ρ,10≤q.2 := Measure.quasiMeasurePreserving_snd.ae
    ((VisitCoefficientOmegaResidual.supportP C).mono (fun _ h=>h.1.le))
  have iU : Integrable U (μ.prod ρ) := by
    refine iL.bdd_mul (c:=|δ|) (measurable_fst.mul_const δ).aestronglyMeasurable ?_
    filter_upwards [hS] with q hq
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hq.1]
    exact mul_le_of_le_one_left (abs_nonneg δ) (hq.2.trans (by norm_num))
  have hExact : ∀ᵐ q ∂μ.prod ρ,t₀ C r*(R q-U q)=Q q+D q := by
    filter_upwards [hS,hP] with q hq hp
    exact angle_fixed C r hStar hist step hd ν E c g hq hp hϑ hKL
  obtain ⟨iR,iErr,hSplit,hPay,hAbs⟩ := V0808GainChronologicalPaidError.join μ ρ hτ R U Q D iU hM' hExact
  change Integrable L (μ.prod ρ) at iL
  change ∀ᵐ s ∂μ,(∫p,L (s,p) ∂ρ)=Kpath C Λ {r with red:=ζ'} s at hL
  have hI : (∫s,L s ∂μ.prod ρ)≤uniformCurvatureCap C Λ ν := by
    rw [integral_prod L iL,integral_congr_ae hL]
    have hCurv := (V0808GainChronologicalCurvature.finite_curvature C Λ ν hKL {r with red:=ζ'} μ).2
    have hBound (s : ℝ) : Kpath C Λ {r with red:=ζ'} s≤uniformCurvatureCap C Λ ν := by
      unfold Kpath rowZ uniformCurvatureCap
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
        (V0808GainTableRowFinite.row C r.start.property r.clock Λ ν hKL ζ' r.row s)
    have h := integral_mono hCurv (integrable_const (uniformCurvatureCap C Λ ν)) hBound
    simpa only [integral_const,probReal_univ,one_smul] using h
  have hU : (∫z,|U z| ∂μ.prod ρ)≤|δ| * uniformCurvatureCap C Λ ν := by
    have hCmp : ∀ᵐ q ∂μ.prod ρ,|U q|≤|δ| * L q := by
      filter_upwards [hS] with q hq
      have hL₀ : 0≤L q := integral_nonneg (fun _=>sq_nonneg _)
      change |(q.1*δ)*L q|≤|δ| * L q
      rw [abs_mul,abs_mul,abs_of_nonneg hq.1,abs_of_nonneg hL₀]
      exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_left (abs_nonneg δ) (hq.2.trans (by norm_num))) hL₀
    have h := integral_mono_ae iU.abs (iL.const_mul |δ|) hCmp
    rw [integral_const_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_left hI (abs_nonneg _))
  have hRU : (∫z,|R z-U z| ∂μ.prod ρ)≤P/(t₀ C r) :=
    (le_div_iff₀ hτ).2 (by simpa only [mul_comm] using hAbs)
  have hT : (∫z,|R z| ∂μ.prod ρ)≤P/(t₀ C r)+|δ| * uniformCurvatureCap C Λ ν := by
    have hCmp (q : T2) : |R q|≤|R q-U q|+|U q| := by
      simpa only [sub_add_cancel] using abs_add_le (R q-U q) (U q)
    have h := integral_mono iR.abs ((iR.sub iU).abs.add iU.abs) hCmp
    change (∫z,|R z| ∂μ.prod ρ)≤∫z,|R z-U z|+|U z| ∂μ.prod ρ at h
    have iAbs : Integrable (fun z : T2=>|R z-U z|) (μ.prod ρ) := (iR.sub iU).abs
    have iAbsU : Integrable (fun z : T2=>|U z|) (μ.prod ρ) := iU.abs
    rw [integral_add iAbs iAbsU] at h
    exact h.trans (add_le_add hRU hU)
  refine ⟨fun s=>∫p,(t₀ C r)⁻¹*(Q (s,p)+D (s,p)) ∂ρ,iR,iErr,?_ ,hPay,hT⟩
  filter_upwards [hSplit,hL] with s hSplit hL
  have eU : (∫p,U (s,p) ∂ρ)=(s*δ)*(∫p,L (s,p) ∂ρ) := by
    change (∫p,(s*δ)*L (s,p) ∂ρ)=_
    exact integral_const_mul (s*δ) (fun p=>L (s,p))
  rw [hSplit,eU,hL]
  rw [uniform_at C r ϑ]

/-- Same actual two lanes, one coefficient. No expenditure is charged
twice in the chronological primitive bound supplied to the receiver. -/
theorem paired (C : Data d) (hA : Amin≤C.A) (hd : 0<d)
    (r : Path C) (hStar : r.row≠some none) (hτ : 0<t₀ C r)
    (hist : Hist) (step : ℕ) (ν : Measure X) [IsProbabilityMeasure ν]
    (E : S C≃S C) (c : Fin (M C.p (n C))→ℝ) (g : Geometry C r E c) :
    let Λ := phaseLaw C.frame (n C) (theta C) hist (step+1)
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame (n C) (theta C) hist (step+1)).1
    klDiv Λ (ν.prod (stdGaussian X))≠⊤ →
    let surv := survivalMeasure d (step+1)
    let μ := law d (step+1)
    let ρ := bracketMeasure C.L
    let Rₛ := lengthRate C r hist step E c
    let Rϑ := angleRate C r hist step E c
    let P := cost K C*√C.a*(bill C step Λ ν (fisher C (n C) (theta C) hist step)).toReal
    ∃ Eₛ : ℝ→ℝ, Integrable Rₛ (surv.prod ρ) ∧ Integrable Eₛ surv ∧
      (∀ᵐ s ∂surv, (∫p,Rₛ (s,p) ∂ρ)=(t₀ C r+coefficient C r)*Kpath C Λ r s+Eₛ s) ∧
      ∀ϑ∈Ioo (0:ℝ) 1, ∃ Eζ : ℝ→ℝ, Integrable (Rϑ ϑ) (μ.prod ρ) ∧ Integrable Eζ μ ∧
      (∀ᵐ s ∂μ,(∫p,Rϑ ϑ (s,p) ∂ρ)=s*coefficient C r*Kpath C Λ (scalePath C r ϑ) s+Eζ s) ∧
      (|t₀ C r*(∫s,Eζ s ∂μ)|+|t₀ C r*VisitLengthOmega.omega d (step+1) Eₛ|≤2*P) ∧
      (∫z,|Rϑ ϑ z| ∂μ.prod ρ)≤P/(t₀ C r)+|coefficient C r| * uniformCurvatureCap C Λ ν := by
  intro Λ hKL surv μ ρ Rₛ Rϑ P
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame (n C) (theta C) hist (step+1)).1
  obtain ⟨Eₛ,iRₛ,iEₛ,hS,hPay⟩ := length C hA hd r hStar hτ hist step ν E c g hKL
  refine ⟨Eₛ,iRₛ,iEₛ,hS,?_⟩
  intro ϑ hϑ
  obtain ⟨Eζ,iRϑ,iEζ,hA,hAng,hJ⟩ := angle C hA hd r hStar hτ hist step ν E c g hϑ hKL
  exact ⟨Eζ,iRϑ,iEζ,hA,V0808GainChronologicalPaidError.both hτ d (step+1) Eₛ Eζ hPay hAng,hJ⟩

end
end ColdStartV13.V0808GainChronologicalRatePaid
#assert_standard_axioms ColdStartV13.V0808GainChronologicalRatePaid.select
#assert_standard_axioms ColdStartV13.V0808GainChronologicalRatePaid.length
#assert_standard_axioms ColdStartV13.V0808GainChronologicalRatePaid.angle
#assert_standard_axioms ColdStartV13.V0808GainChronologicalRatePaid.paired
