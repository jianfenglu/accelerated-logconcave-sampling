import ColdStartV13.V0903TimeSourceTail
import ColdStartV13.V0903TimeNativeVelocity
import ColdStartV13.VisitTerminalFullArrayPack
import ColdStartV13.VisitTerminalRealizeInput
import ColdStartV13.ClockScheduledDataCore
import ColdStartV13.VisitTerminalOriginalCompactEta
import ColdStartV13.KineticSourceClockSelectorCore
import ColdStartV13.VisitTerminalShearPrice
import ColdStartV13.VisitTameChartDensity

namespace ColdStartV13.V0903TimeOriginalFamily
open Real Filter MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning (Space ArraySpace lift)
open ColdStartV13.VisitNativeAncestralDensity (State vol reindex)
open ColdStartV13.VisitNativeTraceRead (peek)
open ColdStartV13.VisitActualTraceSlots (physicalCount)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitRankOneGaussian (replaceProjection)
open ColdStartV13.VisitAmbientGainPDE (raw full)
open ColdStartV13.VisitChartDivergence (push div)
open ColdStartV13.VisitChartContinuity (obs)
open ColdStartV13.VisitSubarrayCoordinates (spareCompletion spareCompletion_unit)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M paths paths_inj)
open ColdStartV13.VisitStackAuxiliaryColumnIdentity (physicalCoeffs)
open ColdStartV13.VisitStackAuxiliaryCompactColumn (reduceAt)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitOuterArithmetic (sampleLength)
open ColdStartV13.VisitActualMixedGainTape ColdStartV13.VisitReducedArrayGainGeometry ColdStartV13.VisitReducedInitialRow
open ColdStartV13.VisitTerminalUnitTaggedDensity (inputLaw)
open ColdStartV13.ScheduledComparisonLaw (phaseLaw)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.VisitFiniteGaussianProjection (TameRatio)
open scoped Topology
noncomputable section
local notation "Wn" => VisitStackAuxiliaryFullLabels.size
variable {d : ℕ}
local notation "X" => Space d

def fill {n : ℕ} (μ : Measure (X×X)) (a : Fin (n+1)→ℝ) : Measure (State d (n+1)) :=
  (μ.prod (stdGaussian (ArraySpace (n+1) d))).map (fun z=>(z.1.1,replaceProjection (lift a) z.1.2 z.2))

private theorem cast_fill {n m : ℕ} (e : n=m) (μ : Measure (X×X)) (a : Fin n→ℝ) :
    reindex (congrArg (·+1) e) (fill μ (spareCompletion a))=fill μ (spareCompletion (fun i=>a (i.cast e.symm))) := by
  subst m; rfl

theorem coef_jet {m : ℕ} (η : ℝ→Fin m→ℝ) {s : ℝ} (hη : ContDiffAt ℝ 1 η s) (h : ∑i,(η s i)^2<1) :
    ContDiffAt ℝ 1 (fun t=>spareCompletion (η t)) s := by
  apply contDiffAt_pi.2
  intro i
  induction i using Fin.lastCases with
  | cast i =>
    simpa only [spareCompletion,Fin.snoc_castSucc] using (contDiffAt_pi.1 hη i)
  | last =>
    have M : ContDiffAt ℝ 1 (fun t=>∑i,(η t i)^2) s :=
      ContDiffAt.sum (fun i _=>(contDiffAt_pi.1 hη i).pow 2)
    simp only [spareCompletion,Fin.snoc_last]
    exact (contDiffAt_const.sub M).sqrt (sub_pos.mpr h).ne'

private theorem priced_density {n:ℕ}(C:State d n≃State d n)(c:ContDiff ℝ 3 C)(i:ContDiff ℝ 3 C.symm)
    (hC:VisitStackPriceCalculus.Priced C)(hI:VisitStackPriceCalculus.Priced C.symm)(f:State d n→ℝ)(df:ContDiff ℝ 2 f)(tf:TameRatio f 1):
    (densityLaw (vol d n) f).map C=densityLaw (vol d n) (obs C f) ∧ ContDiff ℝ 2 (obs C f) ∧ TameRatio (obs C f) 1:=by
  let :(vol d n).IsAddHaarMeasure:=Measure.prod.instIsAddHaarMeasure _ _
  exact VisitTameChartDensity.tame_density_after_priced_chart (vol d n) C c i hC hI f df tf

/-- Each fixed reduced trajectory extends through the entire closed clock
interval using a single full-tree chart and a single likelihood k. The
one-time Gaussian envelopes are derived from the true old phase for every
unit coefficient; neither endpoint is assumed to be a sampled length. -/
theorem all_times (D : Data d) :
    let h := D.H-1
    let ξ := Precision.ξ D.A D.k D.κ
    ∃ C : State d (M D.p h)≃State d (M D.p h),
    (∃ E : VisitTerminalAllNodeTape.B D.p h d≃VisitTerminalAllNodeTape.B D.p h d,C=VisitTerminalFullArrayPack.native E) ∧
    (∀g₁ g₂ x,let z := VisitTerminalRealizeInput.draw g₁ g₂ (VisitTerminalFullArrayPack.pack D.p h d x)
      (C x).1=VisitContinuousReadoutGrowth.rootReadout D.frame g₁ g₂ 1 z ∧
      (C x).1=x.1+(1/2:ℝ) • VisitNativeTraceRead.peek (VisitStackAuxiliaryFullLabels.slot none) (C x) ∧
      ∀w:VisitTerminalAllNodeTape.N D.p h,
        (VisitNativeTraceRead.peek (VisitStackAuxiliaryFullLabels.slot (some (.inl w))) (C x),
          VisitNativeTraceRead.peek (VisitStackAuxiliaryFullLabels.slot (some (.inr w))) (C x))=
        VisitLocalActualRayEnvelope.actualLocalReadout D.frame g₁ g₂ w.val VisitTerminalAllVisitChart.zeroGain z) ∧
    (ContDiff ℝ 3 C ∧ ContDiff ℝ 3 C.symm ∧
      (∀y,peek (Fin.last (physicalCount D.p h+Wn D.p h)) (C y)=peek (Fin.last _) y) ∧
      ∀y w,C (y+VisitNativeTraceRead.atom (Fin.last (physicalCount D.p h+Wn D.p h)) w)=
        C y+VisitNativeTraceRead.atom (Fin.last _) w) ∧
    ∀(hist:ℕ→ℝ×ℝ)(step:ℕ)(ζ:Reduction D.p (h+1)),
      let P := phaseLaw D.frame h ξ hist (step+1)
      let η := physicalCoeffs ζ
      let c := fun t=>spareCompletion (η t)
      ∃k:Joint X→ℝ,ContDiff ℝ 2 k ∧ (∀z,0<k z) ∧
        let f := fun t=>obs C (raw k (c t))
        let vel := fun t=>push C (full k (c t) (deriv c t))
        (∀t, ContDiff ℝ 1 (vel t) ∧ ∃M≥0,∀z,‖vel t z‖≤M*(1+‖z‖)) ∧
        ∀s∈Set.Icc (0:ℝ) (1/16),TameRatio (f s) 1 ∧ ContDiff ℝ 2 (f s) ∧ IsProbabilityMeasure ((fill P (c s)).map C) ∧
          (∀ᶠ t in 𝓝 s, (fill P (c t)).map C=densityLaw (vol d (M D.p h)) (f t) ∧
            ∀z,HasDerivAt (fun v=>log (f v z)) (-div (vel t) z-fderiv ℝ (log ∘ f t) z (vel t z)) t) ∧
          let j := fun t z=>deriv (fun v=>f v z) t
          ∃L>0,∃U>0,∃H≥0,∃a>0,∃b>0,∀ᶠ t in 𝓝 s,Continuous (f t) ∧ Continuous (j t) ∧
            ∀z,HasDerivAt (fun v=>f v z) (j t z) t ∧ L*exp (-b*‖z‖^2)≤f t z ∧
              f t z≤U*exp (-a*‖z‖^2) ∧ ‖j t z‖≤H*exp (-a*‖z‖^2) := by
  intro h ξ
  let hA : 90≤D.A := by have := D.hA;omega
  have hmξ := Precision.m_pos (A:=D.A) (K:=D.k) (by have := D.k16;omega) (zero_le_one.trans D.hk)
  have hξ : 0<ξ := by dsimp only [ξ,Precision.ξ];positivity
  obtain ⟨E,he,hi,⟨heP,hiP⟩,himp⟩ := VisitTerminalShearPrice.actual hA D.k16 rfl D.cut
    D.hk D.hsc D.hU D.hlip D.x₀ D.hmode h
  let C := VisitTerminalFullArrayPack.native E
  obtain ⟨hC,hI,hR,hS,hT⟩ := VisitTerminalFullArrayPack.actual E he hi
  obtain ⟨price,invPrice⟩ := VisitStackPriceCalculus.parallel_priced (VisitTerminalFullArrayPack.pack D.p h d)
    (VisitTerminalFullArrayPack.fill D.p h d) (VisitTerminalFullArrayPack.right_inv D.p h d) E heP hiP
  refine ⟨C,⟨E,rfl⟩,?_,⟨hC,hI,hS,hT⟩,?_⟩
  · intro g₁ g₂ x z
    obtain ⟨hY,_,hT,hAll⟩ := himp g₁ g₂ z
    have hz : VisitTerminalAllNodeTape.source (p:=D.s*D.A) g₁ g₂ z=VisitTerminalFullArrayPack.pack D.p h d x:=
      VisitTerminalRealizeInput.realized g₁ g₂ (VisitTerminalFullArrayPack.pack D.p h d x)
    have ep : E (VisitTerminalAllNodeTape.source (p:=D.s*D.A) g₁ g₂ z)=VisitTerminalFullArrayPack.pack D.p h d (C x):=(congrArg E hz).trans (hR x).symm
    rw [ep] at hY hT hAll
    exact ⟨hY,hT,hAll⟩
  intro hist step ζ P η c
  let m := M D.p h
  let : (vol d m).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  let C₂ := hC.of_le (show (2:WithTop ℕ∞)≤3 by norm_num)
  let I₂ := hI.of_le (show (2:WithTop ℕ∞)≤3 by norm_num)
  obtain ⟨k,hk,hp,⟨K,hK,grad⟩,hLaw,hPDE⟩ := V0903UnitTimeLaw.phase D.frame h hξ hist step C C₂ I₂
  refine ⟨k,hk,hp,?_⟩
  intro f vel
  refine ⟨fun t=>V0903TimeNativeVelocity.actual C C₂ I₂ price invPrice k hk hp hK.le grad (c t) (deriv c t),?_⟩
  intro s hs
  have hcη : ContDiff ℝ 1 η := contDiff_pi.2 (fun j=>contDiff_id.mul contDiff_const)
  have w := (VisitStackAuxiliaryColumnIdentity.physical_mass ζ s).trans_le (VisitCoefficientPhysicalPath.retained_mass D.p1 ζ s)
  have mass : (∑j,(η s j)^2)<1 := w.trans_lt (by nlinarith [mul_nonneg hs.1 (sub_nonneg.mpr hs.2)])
  have mc : Continuous (fun t=>∑j,(η t j)^2) := continuous_finsetSum _ (fun j _=>(contDiff_pi.1 hcη j).continuous.pow 2)
  have hc := coef_jet η hcη.contDiffAt mass
  have sources (t) (ht:(∑j,(η t j)^2)<1) : (fill P (c t)).map C=densityLaw (vol d m) (f t) ∧ ContDiff ℝ 2 (f t) ∧ TameRatio (f t) 1 := by
    obtain ⟨old,tame⟩ := hLaw (c t) (spareCompletion_unit _ ht.le)
    change fill P (c t)=_ at old
    obtain ⟨e,dens,p⟩ := priced_density C hC hI
      price invPrice (raw k (c t)) (VisitAmbientGainPDE.raw_jets k hk hp _).1 tame
    exact ⟨(congrArg (fun m=>m.map C) old).trans e,dens,p⟩
  let : IsProbabilityMeasure P := (ScheduledComparisonLaw.phaseLaw_hasMoment D.frame h ξ hist (step+1)).1
  let : IsProbabilityMeasure (fill P (c s)) := by unfold fill;infer_instance
  refine ⟨(sources s mass).2.2,(sources s mass).2.1,inferInstance,?_,?_⟩
  · filter_upwards [mc.continuousAt.eventually_lt continuousAt_const mass,hc.eventually (by simp)] with t ht hct
    refine ⟨(sources t ht).1,hPDE c (deriv c t) t (fun j=>?_) ?_⟩
    · exact (ContinuousLinearMap.proj j).hasFDerivAt.comp_hasDerivAt t (hct.differentiableAt one_ne_zero).hasDerivAt
    · exact (mc.continuousAt.eventually_lt continuousAt_const ht).mono (fun u hu=>spareCompletion_unit _ hu.le)
  · obtain ⟨J,_,hi⟩ := invPrice
    exact V0903TimeSourceTail.strong_jet C C₂ I₂ (J:=J) (fun z=>(hi.diff z).hasFDerivAt.le_of_lipschitz hi.lip)
      k hk hp hK.le grad c hc (sources s mass).2.2

/-- At a sampled clock the coefficient-defined old law is *literally* the
initial tagged padded law used by the existing analytic-score machinery,
before choosing or applying a chart. -/
theorem sampled (D:Data d) (hist:ℕ→ℝ×ℝ) (step time:ℕ) (g₁ g₂:ℝ)
    (ζ:Reduction D.p ((D.H-1)+1)) :
    let h := D.H-1
    let ξ := Precision.ξ D.A D.k D.κ
    let e := paddedRows_length D.p (h+1) (Wn D.p h) g₁ g₂
    let α := fun i=>reduceAt ζ (i.cast e)
    let P := phaseLaw D.frame h ξ hist (step+1)
    reindex (congrArg (·+1) e) (inputLaw D.frame h ξ hist step (h+1) (Wn D.p h) time g₁ g₂ (paths D.p h) α)=
      fill P (spareCompletion (physicalCoeffs ζ (sampleLength (1/16) g₁ g₂))) := by
  intro h ξ e α P
  let initial := reduced (paddedCoeff D.p (h+1) (Wn D.p h) g₁ g₂) α
  have Q := V0903UnitTimeLaw.tagged D.frame (grid:=D.p) h ξ hist step (h+1) (Wn D.p h) time g₁ g₂
    (paths D.p h) (paths_inj D.p h) α
  change inputLaw D.frame _ ξ hist step _ _ time g₁ g₂ _ α=fill P (spareCompletion initial) at Q
  rw [Q,cast_fill e P initial]
  exact congrArg (fun η=>fill P (spareCompletion η)) (VisitStackAuxiliaryCompactColumn.literal ζ g₁ g₂).symm

/-- The old physical law used for both time entropies on every selected
original history and every genuine reduced trajectory. At sampled time it
is exactly the actual padded, tagged and charted checkpoint law; its full
normalized density and its time PDE hold throughout a neighborhood using
the same old phase and fixed chart. -/
theorem actual (D : Data d) :
    let h := D.H-1
    let ξ := Precision.ξ D.A D.k D.κ
    ∃ C : State d (M D.p h)≃State d (M D.p h),
    (∃ E : VisitTerminalAllNodeTape.B D.p h d≃VisitTerminalAllNodeTape.B D.p h d,C=VisitTerminalFullArrayPack.native E) ∧
    (∀g₁ g₂ x,let z := VisitTerminalRealizeInput.draw g₁ g₂ (VisitTerminalFullArrayPack.pack D.p h d x)
      (C x).1=VisitContinuousReadoutGrowth.rootReadout D.frame g₁ g₂ 1 z ∧
      (C x).1=x.1+(1/2:ℝ) • VisitNativeTraceRead.peek (VisitStackAuxiliaryFullLabels.slot none) (C x) ∧
      ∀w:VisitTerminalAllNodeTape.N D.p h,
        (VisitNativeTraceRead.peek (VisitStackAuxiliaryFullLabels.slot (some (.inl w))) (C x),
          VisitNativeTraceRead.peek (VisitStackAuxiliaryFullLabels.slot (some (.inr w))) (C x))=
        VisitLocalActualRayEnvelope.actualLocalReadout D.frame g₁ g₂ w.val VisitTerminalAllVisitChart.zeroGain z) ∧
    ∀(hist : ℕ→ℝ×ℝ)(step time : ℕ)(g₁ g₂:ℝ)(ζ:Reduction D.p (h+1)),
      let s := sampleLength (1/16) g₁ g₂
      let e := paddedRows_length D.p (h+1) (Wn D.p h) g₁ g₂
      let α := fun i=>reduceAt ζ (i.cast e)
      let old := (reindex (congrArg (·+1) e)
        (inputLaw D.frame h ξ hist step (h+1) (Wn D.p h) time g₁ g₂ (paths D.p h) α)).map C
      let P := phaseLaw D.frame h ξ hist (step+1)
      let η := fun t=>physicalCoeffs ζ t
      let c := fun t=>spareCompletion (η t)
      old=(fill P (c s)).map C ∧
      ∃k:Joint X→ℝ, ContDiff ℝ 2 k ∧ (∀z,0<k z) ∧
        let f := fun t=>obs C (raw k (c t))
        let vel := fun t=>push C (full k (c t) (deriv c t))
        TameRatio (f s) 1 ∧ ContDiff ℝ 2 (f s) ∧ IsProbabilityMeasure ((fill P (c s)).map C) ∧
        (∀ᶠ t in 𝓝 s, (fill P (c t)).map C=densityLaw (vol d (M D.p h)) (f t) ∧
          ∀z,HasDerivAt (fun v=>log (f v z)) (-div (vel t) z-fderiv ℝ (log ∘ f t) z (vel t z)) t) ∧
        let j := fun t z=>deriv (fun v=>f v z) t
        ∃L>0,∃U>0,∃H≥0,∃a>0,∃b>0,∀ᶠ t in 𝓝 s,Continuous (f t) ∧ Continuous (j t) ∧
          ∀z,HasDerivAt (fun v=>f v z) (j t z) t ∧ L*exp (-b*‖z‖^2)≤f t z ∧
          f t z≤U*exp (-a*‖z‖^2) ∧ ‖j t z‖≤H*exp (-a*‖z‖^2) := by
  intro h ξ
  obtain ⟨C,EC,rows,_,all⟩ := all_times D
  refine ⟨C,EC,rows,?_⟩
  intro hist step time g₁ g₂ ζ s e α old P η c
  have rawEq : old=(fill P (c s)).map C :=
    congrArg (fun m=>m.map C) (sampled D hist step time g₁ g₂ ζ)
  obtain ⟨k,hk,pk,_,hall⟩ := all hist step ζ
  have hs := KineticSourceClockSelector.sampleLength_mem_Ico g₁ g₂
  exact ⟨rawEq,k,hk,pk,hall s ⟨(show (0:ℝ)≤1/32 by norm_num).trans hs.1,hs.2.le⟩⟩

end
end ColdStartV13.V0903TimeOriginalFamily
#print axioms ColdStartV13.V0903TimeOriginalFamily.all_times
#print axioms ColdStartV13.V0903TimeOriginalFamily.actual
