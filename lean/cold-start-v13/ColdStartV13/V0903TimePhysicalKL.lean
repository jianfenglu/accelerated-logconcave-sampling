import ColdStartV13.V0903TimeOriginalFamily
import ColdStartV13.V0903TimePhysicalRead
import ColdStartV13.V0903TimeTape
import ColdStartV13.V0903TimePhysicalDrop
import ColdStartV13.V0903TimeMarginalFluxBound
import ColdStartV13.V0903TimeObservedKL
import ColdStartV13.V0903OriginalReference
import ColdStartV13.KineticSourceClockSelectorCore

namespace ColdStartV13.V0903TimePhysicalKL
open Filter Real MeasureTheory ProbabilityTheory InformationTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning (Space ArraySpace lift)
open ColdStartV13.VisitNativeAncestralDensity (State vol)
open ColdStartV13.VisitNativeTraceRead (peek)
open ColdStartV13.VisitTerminalPaddedFrame (act ncol)
open ColdStartV13.VisitTerminalFrozenSide (side slot)
open ColdStartV13.VisitSubarrayCoordinates (spareCompletion)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M)
open ColdStartV13.VisitStackAuxiliaryColumnIdentity (physicalCoeffs)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitOuterArithmetic (sampleLength)
open ColdStartV13.VisitAmbientGainPDE (raw)
open ColdStartV13.VisitChartContinuity (obs)
open ColdStartV13.ScheduledComparisonLaw (phaseLaw)
open ColdStartV13.RelativeDeBruijn (densityLaw logRatio)
open ColdStartV13.VisitFiniteGaussianProjection (TameRatio)
open ColdStartV13.VisitComplementDensity (pairDensity)
open ColdStartV13.VisitTerminalBetaGaussianMassMeasure (HasGaussianMass)
open ColdStartV13.V0903OUFibre (observe)
open ColdStartV13.V0903TimeTwoNoise (shear)
open ColdStartV13.V0903TimeOriginalFamily (fill)
open ColdStartV13.V0903TimeWindow (window)
open ColdStartV13.VisitActualTraceSlots (physicalCount)
open ColdStartV13.HeatTail (heatLaw)
open ColdStartV13.HeatEquation (density)
open ColdStartV13.GibbsCurvature (scaledPotential gibbs)
open scoped ENNReal Topology
noncomputable section
variable {d m : ℕ}
local notation "X" => Space d
local notation "S" => State d (m+1)
local notation "Tape" => (S×X)×X
local notation "Full" => (X×X)×X
local notation "Bank" => ArraySpace (m+1) d
local notation "Wn" => VisitStackAuxiliaryFullLabels.size

def integrand (f : ℝ→S→ℝ) (η : ℝ→Fin m→ℝ) (i : Fin m) (β c : ℝ) (base : S→L[ℝ]X)
    (t : ℝ) (z : Tape) : ℝ :=
  (f t z.1.1*window ((c*η t i)^2) ((base+c • mean (d:=d) (η t) i : S→L[ℝ]X) z.1.1) z.1.2)*
    window (1-β^2) (β • activeMap (η t) z.1.1) z.2

/-- Exactly the Haar tangent after the chosen fibre has been integrated.
The retained and projected signed densities are obtained by separate fixed
coordinate permutations of two windows on the very same old state. -/
def flux {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    (n : Measure Y) (q : Measure Z) (dropMap : Y×Z→Tape) (F : ℝ→Tape→ℝ) (g : Y→ℝ) (s : ℝ) : ℝ :=
  ∫y,(∫z,deriv (fun t=>F t (dropMap (y,z))) s ∂q)*logRatio (fun x=>∫z,F s (dropMap (x,z)) ∂q) g y ∂n

def tangent {Y Z : Type*} [MeasurableSpace Z] (q : Measure Z) (dropMap : Y×Z→Tape)
    (F : ℝ→Tape→ℝ) (s : ℝ) (x:Y) : ℝ := ∫z,deriv (fun t=>F t (dropMap (x,z))) s ∂q

def normalized {Y Z : Type*} [MeasurableSpace Z] (q : Measure Z) (dropMap : Y×Z→Tape)
    (F : ℝ→Tape→ℝ) (s : ℝ) (x:Y) : ℝ := ∫z,F s (dropMap (x,z)) ∂q

def signedLaw {Y : Type*} [MeasurableSpace Y] [NormedAddCommGroup Y] (n:Measure Y) (p j:Y→ℝ) (M:ℝ→Measure Y) (s:ℝ) : Prop :=
  M s=densityLaw n p ∧ Continuous p ∧ Continuous j ∧ (∀y,0<p y) ∧
  (∀φ:Y→ℝ,Measurable φ→∀K:ℝ,0≤K→(∀x,‖φ x‖≤K)→HasDerivAt (fun t=>∫x,φ x ∂M t) (∫x,φ x*j x ∂n) s) ∧
  ∃l>0,∃u>0,∃a>0,∃b>0,∃H≥0,∀x,l*exp (-b*‖x‖^2)≤p x ∧ p x≤u*exp (-a*‖x‖^2) ∧ ‖j x‖≤H*exp (-a*‖x‖^2)

/-- Direct weak duality at the *same* physical clock as the entropy
derivative: test the Haar tangent of either retained law against the
clock velocity on the empirical two-noise original tape. -/
def tapeReads {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasurableSpace Y]
    (n:Measure Y) (j:Y→ℝ) (P:Measure Tape) (T:ℝ→Tape→L[ℝ]Y) (V:S→S) (s:ℝ) : Prop :=
  ∀(φ:Y→ℝ),ContDiff ℝ 2 φ→∀K:ℝ,0≤K→(∀y,‖φ y‖≤K ∧ ‖fderiv ℝ φ y‖≤K)→
    (∫x,φ x*j x ∂n)=(∫z,fderiv ℝ φ (T s z) (T s ((V z.1.1,0),0)+deriv T s z) ∂P)

set_option maxHeartbeats 850000 in
theorem native (μ : ℝ→Measure S) (η : ℝ→Fin m→ℝ) (i : Fin m) {β s : ℝ}
    (hb : β^2<1) (hi : 0<η s i) (hη : ContDiffAt ℝ 1 η s) (hc : ContDiffAt ℝ 1 (fun t=>spareCompletion (η t)) s)
    (f j : ℝ→S→ℝ) (hμ : ∀ᶠ t in 𝓝 s,μ t=densityLaw (vol d (m+1)) (f t))
    {L U H a b : ℝ} (hL : 0<L) (hU : 0<U) (hH : 0≤H) (ha : 0<a) (hb' : 0<b)
    (hOld : ∀ᶠ t in 𝓝 s,Continuous (f t) ∧ Continuous (j t) ∧ ∀z,HasDerivAt (fun r=>f r z) (j t z) t ∧
      L*exp (-b*‖z‖^2)≤f t z ∧ f t z≤U*exp (-a*‖z‖^2) ∧ ‖j t z‖≤H*exp (-a*‖z‖^2))
    (g : Full→ℝ) (q : X×X→ℝ) (hg : TameRatio g 1) (hq : TameRatio q 1) :
    let V := (volume : Measure X).prod (volume : Measure X)
    let N := V.prod (volume : Measure X)
    let J := fun t=>(klDiv (moved μ η i β t) (densityLaw N g)).toReal
    let K := fun t=>(klDiv (kept μ η i β t) (densityLaw V q)).toReal
    let J' := flux N volume V0903TimePhysicalDrop.keep.symm (integrand f η i β 1 0) g s
    let K' := flux V (vol d (m+1)) V0903TimePhysicalDrop.projected.symm (integrand f η i β (1/2) (fst ℝ X Bank)) q s
    klDiv (moved μ η i β s) (densityLaw N g) ≠ ⊤ ∧ klDiv (kept μ η i β s) (densityLaw V q) ≠ ⊤ ∧
            HasDerivAt (J-K) (J'-K') s ∧
      (∃A≥0,∀ᶠt in 𝓝 s,‖flux N volume V0903TimePhysicalDrop.keep.symm (integrand f η i β 1 0) g t-
        flux V (vol d (m+1)) V0903TimePhysicalDrop.projected.symm (integrand f η i β (1/2) (fst ℝ X Bank)) q t‖≤A) ∧
      signedLaw N (normalized volume V0903TimePhysicalDrop.keep.symm (integrand f η i β 1 0) s)
        (tangent volume V0903TimePhysicalDrop.keep.symm (integrand f η i β 1 0) s) (moved μ η i β) s ∧
      signedLaw V (normalized (vol d (m+1)) V0903TimePhysicalDrop.projected.symm (integrand f η i β (1/2) (fst ℝ X Bank)) s)
        (tangent (vol d (m+1)) V0903TimePhysicalDrop.projected.symm (integrand f η i β (1/2) (fst ℝ X Bank)) s) (kept μ η i β) s := by
  intro V N J K J' K'
  let l := VisitLiteralColumnVelocity.liftColumnCLM (m+1) d
  let R : (X→L[ℝ]Bank)≃ₗᵢ[ℝ](Bank→L[ℝ]X) := ContinuousLinearMap.adjoint
  have lc : ContDiffAt ℝ 1 (fun t=> lift (d:=d) (spareCompletion (η t))) s := l.contDiff.contDiffAt.comp s hc
  have rc := R.toContinuousLinearEquiv.contDiff.contDiffAt.comp s lc
  have ac : ContDiffAt ℝ 1 (fun t=>activeMap (d:=d) (η t)) s := rc.clm_comp contDiffAt_const
  have ec := contDiffAt_pi.1 hη i
  have nc : ContDiffAt ℝ 1 (fun t=>mean (d:=d) (η t) i) s := (ec.smul ac).sub contDiffAt_const
  let v := (volume : Measure X)
  have mv : HasGaussianMass v := VisitTerminalBetaGaussianMassMeasure.haar
  have mB : HasGaussianMass (volume : Measure Bank) := VisitTerminalBetaGaussianMassMeasure.haar
  have mV := VisitTerminalBetaGaussianMassMeasure.prod v v mv mv
  have mS := VisitTerminalBetaGaussianMassMeasure.prod v (volume : Measure Bank) mv mB
  let : (vol d (m+1)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  let : N.IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  let : V.IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have posS (b : ℝ) (h : 0<b) : 0<∫x:S,exp (-b*‖x‖^2) ∂vol d (m+1) :=
    integral_pos_of_integrable_nonneg_nonzero (x:=(0:S)) (by fun_prop) (mS b h)
      (fun _=>(exp_pos _).le) (exp_pos _).ne'
  let B := fun t=>β • activeMap (d:=d) (η t)
  have bC : ContDiffAt ℝ 1 B s := (show ContDiffAt ℝ 1 (fun _ : ℝ=>β) s from contDiffAt_const).smul ac
  let A := fun t=>mean (d:=d) (η t) i
  let A' := fun t=> fst ℝ X Bank+(1/2:ℝ) • A t
  have aC : ContDiffAt ℝ 1 A' s := (show ContDiffAt ℝ 1 (fun _ : ℝ=>fst ℝ X Bank) s from contDiffAt_const).add
    ((show ContDiffAt ℝ 1 (fun _ : ℝ=>(1/2:ℝ)) s from contDiffAt_const).smul nc)
  let u := fun t=>(η t i)^2
  let u' := fun t=>((1/2:ℝ)*η t i)^2
  let w := 1-β^2
  let fG:=fun t (z:Tape)=>(f t z.1.1*window (u t) (A t z.1.1) z.1.2)*window w (B t z.1.1) z.2
  have eg:integrand f η i β 1 0=fG:=by
    funext t z
    simp only [integrand,fG,A,B,w,u,one_mul,one_smul,zero_add,smul_apply]
  have hv : 0<w := sub_pos.mpr hb
  have G := V0903TimeObservedKL.actual (vol d (m+1)) N
    (VisitTerminalBetaGaussianMassMeasure.prod _ _ mV mv) (volume : Measure Bank) mB
    (fun _ h=>VisitTerminalBetaMarginalGaussianEnvelope.gaussian_positive h)
    V0903TimePhysicalDrop.keep V0903TimePhysicalDrop.keep_law f j A B u w nc bC (ec.pow 2)
    (sq_pos_of_pos hi) hv hL hU hH ha hb' hOld g hg
  have Q := V0903TimeObservedKL.actual (vol d (m+1)) V mV (vol d (m+1)) mS posS
    V0903TimePhysicalDrop.projected V0903TimePhysicalDrop.projected_law f j A' B u' w aC bC
    ((contDiffAt_const.mul ec).pow 2) (sq_pos_of_pos (mul_pos (by norm_num) hi)) hv
    hL hU hH ha hb' hOld q hq
  let P := fun t=>((densityLaw (vol d (m+1)) (f t)).prod (stdGaussian X)).prod (stdGaussian X)
  let T := fun t (z:Tape)=>((z.1.1,A t z.1.1+sqrt (u t) • z.1.2),B t z.1.1+sqrt w • z.2)
  let T' := fun t (z:Tape)=>((z.1.1,A' t z.1.1+sqrt (u' t) • z.1.2),B t z.1.1+sqrt w • z.2)
  let L := fun t=>(P t).map (Prod.fst ∘ V0903TimePhysicalDrop.keep ∘ T t)
  let L' := fun t=>(P t).map (Prod.fst ∘ V0903TimePhysicalDrop.projected ∘ T' t)
  have E : ∀ᶠ t in 𝓝 s,moved μ η i β t=L t ∧ kept μ η i β t=L' t := by
    filter_upwards [hμ,ec.continuousAt.eventually (lt_mem_nhds hi)] with t ht hp
    dsimp only [moved,kept,L,L',P]; rw [ht]
    constructor
    · congr 1
      funext z
      change ((z.1.1.1,slot (ncol (η t) i) z.1),observe β (slot (act (η t)) z.1,z.2))=_
      rw [V0903TimeTwoNoise.normal,V0903TimeTwoNoise.active]
      change ((z.1.1.1,A t z.1.1+η t i • z.1.2),B t z.1.1+sqrt w • z.2)=
        ((z.1.1.1,A t z.1.1+sqrt ((η t i)^2) • z.1.2),B t z.1.1+sqrt w • z.2)
      rw [sqrt_sq hp.le]
    · congr 1
      funext z
      change (z.1.1.1+(1/2:ℝ) • slot (ncol (η t) i) z.1,observe β (slot (act (η t)) z.1,z.2))=_
      rw [V0903TimeTwoNoise.normal,V0903TimeTwoNoise.active]
      apply Prod.ext
      · change z.1.1.1+(1/2:ℝ) • (A t z.1.1+η t i • z.1.2)=
          (z.1.1.1+(1/2:ℝ) • A t z.1.1)+sqrt (((1/2:ℝ)*η t i)^2) • z.1.2
        rw [smul_add,smul_smul,sqrt_sq (mul_nonneg (by norm_num) hp.le),add_assoc]
      · rfl
  have dJ : HasDerivAt J J' s := by
    apply (show HasDerivAt (fun t=>(klDiv (L t) (densityLaw N g)).toReal) J' s from by
      rw [show J'=flux N volume V0903TimePhysicalDrop.keep.symm fG g s from congrArg (fun F=>flux N volume V0903TimePhysicalDrop.keep.symm F g s) eg]
      exact G.2.1).congr_of_eventuallyEq
    filter_upwards [E] with t ht; dsimp only [J];rw [ht.1]
  have dK : HasDerivAt K K' s := by
    apply Q.2.1.congr_of_eventuallyEq
    filter_upwards [E] with t ht; dsimp only [K];rw [ht.2]
  refine ⟨by rw [E.self_of_nhds.1];exact G.1,by rw [E.self_of_nhds.2];exact Q.1,dJ.sub dK,?_,?_,?_⟩
  · obtain ⟨C,pC,bc⟩:=V0903TimeMarginalFluxBound.actual N
      (VisitTerminalBetaGaussianMassMeasure.prod _ _ mV mv) (volume : Measure Bank) mB
      (fun _ h=>VisitTerminalBetaMarginalGaussianEnvelope.gaussian_positive h)
      V0903TimePhysicalDrop.keep f j A B u w nc bC (ec.pow 2) (sq_pos_of_pos hi) hv hL hU hH ha hb' hOld g hg
    obtain ⟨C',pC',bc'⟩:=V0903TimeMarginalFluxBound.actual V mV (vol d (m+1)) mS posS
      V0903TimePhysicalDrop.projected f j A' B u' w aC bC ((contDiffAt_const.mul ec).pow 2)
      (sq_pos_of_pos (mul_pos (by norm_num) hi)) hv hL hU hH ha hb' hOld q hq
    refine ⟨C+C',add_nonneg pC pC',?_⟩
    filter_upwards [bc,bc'] with t ht ht'
    apply (norm_sub_le ..).trans
    rw [eg]
    exact add_le_add ht ht'
  · have W : signedLaw N (normalized volume V0903TimePhysicalDrop.keep.symm (integrand f η i β 1 0) s)
        (tangent volume V0903TimePhysicalDrop.keep.symm (integrand f η i β 1 0) s) L s := by
      rw [eg]
      exact G.2.2
    exact ⟨E.self_of_nhds.1.trans W.1,W.2.1,W.2.2.1,W.2.2.2.1,fun φ mφ K hK bd=>
      (W.2.2.2.2.1 φ mφ K hK bd).congr_of_eventuallyEq (E.mono (fun t h=>congrArg (fun ν=>∫x,φ x ∂ν) h.1)),W.2.2.2.2.2⟩
  · obtain ⟨law,c₁,c₂,p₀,tests,venv⟩ := Q.2.2
    exact ⟨E.self_of_nhds.2.trans law,c₁,c₂,p₀,fun φ mφ K hK bd=>
      (tests φ mφ K hK bd).congr_of_eventuallyEq (E.mono (fun t h=>congrArg (fun ν=>∫x,φ x ∂ν) h.2)),venv⟩

/-- The native entropy path and its tangent, after substituting the
selected whole-history chart, the scheduled refreshed phase law and both
stationary heat references. The input against which each KL is taken is
explicit and independent of the density representative used in the proof. -/
theorem original (D : Data d) :
    let h := D.H-1
    let ξ := Precision.ξ D.A D.k D.κ
    let m := physicalCount D.p h+Wn D.p h
    let i : Fin m := ⟨0,by
      change 0<physicalCount D.p h+Wn D.p h
      have : 0<physicalCount D.p h := Nat.zero_lt_succ _;omega⟩
    ∃ C : State d (M D.p h)≃State d (M D.p h),
    (∃ E : VisitTerminalAllNodeTape.B D.p h d≃VisitTerminalAllNodeTape.B D.p h d,C=VisitTerminalFullArrayPack.native E) ∧
    (∀g₁ g₂ x,let z := VisitTerminalRealizeInput.draw g₁ g₂ (VisitTerminalFullArrayPack.pack D.p h d x)
      (C x).1=VisitContinuousReadoutGrowth.rootReadout D.frame g₁ g₂ 1 z ∧
      (C x).1=x.1+(1/2:ℝ) • VisitNativeTraceRead.peek (VisitStackAuxiliaryFullLabels.slot none) (C x) ∧
      ∀w:VisitTerminalAllNodeTape.N D.p h,
        (VisitNativeTraceRead.peek (VisitStackAuxiliaryFullLabels.slot (some (.inl w))) (C x),
          VisitNativeTraceRead.peek (VisitStackAuxiliaryFullLabels.slot (some (.inr w))) (C x))=
        VisitLocalActualRayEnvelope.actualLocalReadout D.frame g₁ g₂ w.val VisitTerminalAllVisitChart.zeroGain z) ∧
    (ContDiff ℝ 3 C ∧ ContDiff ℝ 3 C.symm ∧ (∀y,peek (Fin.last m) (C y)=peek (Fin.last m) y) ∧
      ∀y w,C (y+VisitNativeTraceRead.atom (Fin.last m) w)=C y+VisitNativeTraceRead.atom (Fin.last m) w) ∧
    ∀(hist:ℕ→ℝ×ℝ)(step:ℕ)(ζ:Reduction D.p (h+1)),
      let P := phaseLaw D.frame h ξ hist (step+1)
      let η := physicalCoeffs ζ
      let c := fun t=>spareCompletion (η t)
      let μ := fun t=>(fill P (c t)).map C
      let prior₀ := gibbs (scaledPotential D.U D.a)
      let γ := stdGaussian X
      let r := sqrt (1-(1/2:ℝ)^2)
      let Q := ((heatLaw prior₀ (r^2)).prod γ).prod γ
      let R := (heatLaw prior₀ 1).prod γ
      let q := pairDensity (E:=X) (pairDensity (E:=X) (density prior₀ (r^2)))
      let w := pairDensity (E:=X) (density prior₀ 1)
      let v := (volume : Measure X).prod (volume : Measure X)
      let b := v.prod (volume : Measure X)
      ∃k:VisitJointPhaseWhite.Joint X→ℝ,ContDiff ℝ 2 k ∧ (∀z,0<k z) ∧
        let f := fun t=>obs C (raw k (c t))
        ∀s∈Set.Icc (1/32:ℝ) (1/16),μ s=densityLaw (vol d (m+1)) (f s) ∧
        TameRatio (f s) 1 ∧ ContDiff ℝ 2 (f s) ∧ IsProbabilityMeasure (μ s) ∧
        (let vel := VisitChartDivergence.push C (VisitAmbientGainPDE.full k (c s) (deriv c s))
         ContDiff ℝ 1 vel ∧ ∃G≥0,∀y,‖vel y‖≤G*(1+‖y‖)) ∧
        ∀β:ℝ, β^2<1 →
          let J := fun t=>(klDiv (moved μ η i β t) Q).toReal
          let K := fun t=>(klDiv (kept μ η i β t) R).toReal
          let J' := flux b volume V0903TimePhysicalDrop.keep.symm (integrand f η i β 1 0) q s
          let K' := flux v (vol d (m+1)) V0903TimePhysicalDrop.projected.symm
            (integrand f η i β (1/2) (fst ℝ X (ArraySpace (m+1) d))) w s
          let dY := tangent volume V0903TimePhysicalDrop.keep.symm (integrand f η i β 1 0) s
          let dx := tangent (vol d (m+1)) V0903TimePhysicalDrop.projected.symm
            (integrand f η i β (1/2) (fst ℝ X (ArraySpace (m+1) d))) s
          let Z := ((μ s).prod γ).prod γ
          let vel := VisitChartDivergence.push C (VisitAmbientGainPDE.full k (c s) (deriv c s))
          klDiv (moved μ η i β s) Q≠⊤ ∧ klDiv (kept μ η i β s) R≠⊤ ∧ HasDerivAt (J-K) (J'-K') s ∧
          (∃A≥0,∀ᶠt in 𝓝 s,‖flux b volume V0903TimePhysicalDrop.keep.symm (integrand f η i β 1 0) q t-
            flux v (vol d (m+1)) V0903TimePhysicalDrop.projected.symm (integrand f η i β (1/2) (fst ℝ X (ArraySpace (m+1) d))) w t‖≤A) ∧
          signedLaw b (normalized volume V0903TimePhysicalDrop.keep.symm (integrand f η i β 1 0) s) dY (moved μ η i β) s ∧
          signedLaw v (normalized (vol d (m+1)) V0903TimePhysicalDrop.projected.symm
            (integrand f η i β (1/2) (fst ℝ X (ArraySpace (m+1) d))) s) dx (kept μ η i β) s ∧
          tapeReads b dY Z (fun t=>fullRead (η t) i β) vel s ∧ tapeReads v dx Z (fun t=>keptRead (η t) i β) vel s := by
  intro h ξ m i
  obtain ⟨C,⟨E,hE⟩,rows,chart,H⟩ := V0903TimeOriginalFamily.all_times D
  refine ⟨C,⟨E,hE⟩,rows,chart,?_⟩
  intro hist step ζ P η c μ prior₀ γ r Q R q w v b
  obtain ⟨k,hk,pk,growth,all⟩ := H hist step ζ
  refine ⟨k,hk,pk,?_⟩
  intro f s hs
  have h0 : 0≤s := (show (0:ℝ)≤1/32 by norm_num).trans hs.1
  obtain ⟨ft,reg,prob,pde,L,hL,U,hU,G,hG,a,ha,l,hl,old⟩ := all s ⟨h0,hs.2⟩
  have hμ : ∀ᶠ t in 𝓝 s,μ t=densityLaw (vol d (m+1)) (f t) := pde.mono fun _ h=>h.1
  refine ⟨hμ.self_of_nhds,ft,reg,prob,growth s,?_⟩
  intro β hβ J K J' K' dY dx Z₀ vel
  have hrc : 0<r := sqrt_pos.mpr (by norm_num)
  have hr1 : r≤1 := (sqrt_le_one.mpr (by norm_num))
  obtain ⟨tQ,_,qLaw⟩ := V0903OriginalReference.actual D.hk D.pars.1 D.hsc D.hU D.hlip D.x₀ D.hmode hrc hr1
  have tq := VisitTerminalBetaAppendOldGaussianTame.source (E:=X) _ tQ
  obtain ⟨tR,_,_⟩ := V0903OriginalReference.actual D.hk D.pars.1 D.hsc D.hU D.hlip D.x₀ D.hmode
    (show (0:ℝ)<1 by norm_num) (le_refl _)
  simp only [one_pow] at tR
  let : IsProbabilityMeasure prior₀ := (SmoothGibbsCurvature.v13_normalized_posterior_curvature
    D.hk D.pars.1 hrc hr1 D.hsc D.hU.differentiable_one D.hlip D.x₀ D.hmode).1
  obtain ⟨hp,hpos⟩ := HeatEquation.gaussian_density_contDiff_pos prior₀ (show (0:ℝ)<1 by norm_num)
  have rLaw : R=densityLaw v w := by
    dsimp only [R,w,v]
    rw [HeatTail.heatLaw_eq_densityLaw prior₀ (show (0:ℝ)<1 by norm_num)]
    exact VisitTerminalBetaFlatFreshLaw.actual _ _ hp.continuous.measurable (fun x=>(hpos x).le)
  have hM := (VisitStackAuxiliaryColumnIdentity.physical_mass ζ s).trans_le (VisitCoefficientPhysicalPath.retained_mass D.p1 ζ s)
  have mass : (∑j,(η s j)^2)<1 := hM.trans_lt (by nlinarith [mul_nonneg h0 (sub_nonneg.mpr hs.2)])
  have bi : VisitStackAuxiliaryTreeRestriction.body i=(0:Fin (ClockScheduledRetainedColumn.Total D.p (h+1))) :=
    Fin.ext (VisitStackAuxiliaryTreeRestriction.body_phys i (show 0<physicalCount D.p h from Nat.zero_lt_succ _))
  have pos : 0<η s i := by
    change 0<s*ClockScheduledRetainedColumn.bare D.p (h+1) ζ (VisitStackAuxiliaryTreeRestriction.body i)
    rw [bi]
    simpa [ClockScheduledRetainedColumn.bare] using ((show (0:ℝ)<1/32 by norm_num).trans_le hs.1)
  have hcη : ContDiff ℝ 1 η := contDiff_pi.2 (fun _=>contDiff_id.mul contDiff_const)
  have hc := V0903TimeOriginalFamily.coef_jet η hcη.contDiffAt mass
  change Q=densityLaw b q at qLaw
  obtain ⟨lt,lp,dd,cap,fullL,projL⟩ := native μ η i hβ pos hcη.contDiffAt hc f _ hμ hL hU hG ha hl old q w tq tR
  dsimp only [J,K]
  rw [qLaw,rLaw]
  refine ⟨lt,lp,dd,cap,fullL,projL,?_,?_⟩
  all_goals
    intro φ hφ K hK bd
    obtain ⟨hV,N,hN,bdV⟩ := growth s
    let : (vol d (m+1)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
    have mS := VisitTerminalBetaGaussianMassMeasure.prod (volume : Measure X) (volume : Measure (ArraySpace (m+1) d))
      VisitTerminalBetaGaussianMassMeasure.haar VisitTerminalBetaGaussianMassMeasure.haar
    have R := reads_smooth (d:=d) η i β s hcη.contDiffAt hc
  · have dh := fullL.2.2.2.2.1 φ hφ.continuous.measurable K hK (fun y=>(bd y).1)
    have dr := V0903TimeTape.actual (vol d (m+1)) mS μ f _ vel ft.1 hV hN bdV hμ pde.self_of_nhds.2 hL hU hG ha hl old _
      R.1 φ hφ hK bd
    apply dh.unique (dr.congr_of_eventuallyEq ?_)
    exact Filter.Eventually.of_forall fun t=>by
      exact congrArg (fun ν=>∫y,φ y ∂ν) (congrArg (fun A=>(((μ t).prod γ).prod γ).map A)
        (funext (fun z=>(fullRead_apply (d:=d) (η t) i β z).symm)))
  · have dh := projL.2.2.2.2.1 φ hφ.continuous.measurable K hK (fun y=>(bd y).1)
    have dr := V0903TimeTape.actual (vol d (m+1)) mS μ f _ vel ft.1 hV hN bdV hμ pde.self_of_nhds.2 hL hU hG ha hl old _
      R.2 φ hφ hK bd
    apply dh.unique (dr.congr_of_eventuallyEq ?_)
    exact Filter.Eventually.of_forall fun t=>by
      exact congrArg (fun ν=>∫y,φ y ∂ν) (congrArg (fun A=>(((μ t).prod γ).prod γ).map A)
        (funext (fun z=>(keptRead_apply (d:=d) (η t) i β z).symm)))

end
end ColdStartV13.V0903TimePhysicalKL
#assert_standard_axioms ColdStartV13.V0903TimePhysicalKL.original
