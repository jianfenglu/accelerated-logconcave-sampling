import ColdStartV13.VisitTerminalRawCenter
import ColdStartV13.VisitTerminalFullArrayPack
import ColdStartV13.VisitTerminalRealizeInput
import ColdStartV13.VisitStackAuxiliaryBPActualRowView
import ColdStartV13.VisitFreshLocalLogPrices
import ColdStartV13.VisitStackAuxiliaryBPNativeRawCovector

namespace ColdStartV13.VisitStackAuxiliaryBPRawTriple
open Set ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitTerminalAllNodeTape (N level source)
open ColdStartV13.VisitTerminalFullArrayPack (M pack)
open ColdStartV13.VisitTerminalRealizeInput (draw realized)
open ColdStartV13.VisitFiniteRayEnvelope (centerRay)
open ColdStartV13.VisitLocalActualRayEnvelope (actualW actualG rayPath)
open ColdStartV13.VisitController ColdStartV13.VisitGrid
open scoped ContDiff
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d

/-- Actual compact raw triple, smooth on the entire ambient bank.
The witnessed raw centre is the ancestral native function; the W
and G components are the literal labelled packed rows. -/
theorem actual (C : Data d) (hh : h≤C.k) (w : N C.p h) (g₁ g₂ : ℝ) :
    ContDiff ℝ 3 (fun x : State d (M C.p h)=>
      let t := draw g₁ g₂ (pack C.p h d x)
      (centerRay C.frame g₁ g₂ w.val t,actualW w.val t,actualG g₁ g₂ w.val t)) := by
  have hA : 90≤C.A := by have := C.hA; omega
  let l := rayPath w.val
  have hL : l.length=level w := by simp [l,rayPath,level]
  have hl : l.length≤h := hL ▸ w.property.1.le
  obtain ⟨c,hc,_,_,hcRead⟩ := VisitTerminalRawCenter.actual hA C.k16 rfl C.cut C.hk C.hsc C.hU
    C.hlip C.x₀ C.hmode h hh w.val.2.1 w.property.2 l hl
  let P := pack C.p h d
  have hEq : (fun x : State d (M C.p h)=>
      let t := draw g₁ g₂ (P x)
      (centerRay C.frame g₁ g₂ w.val t,actualW w.val t,actualG g₁ g₂ w.val t))=
      fun x=>(c (P x),(P x).2 w) := by
    funext x
    let t := draw g₁ g₂ (P x)
    have ht : source g₁ g₂ t=P x := realized g₁ g₂ _
    have hy : c (source (p:=C.p) (depth:=h) g₁ g₂ t)=centerRay C.frame g₁ g₂ w.val t :=
      hcRead g₁ g₂ t
    exact Prod.ext (hy.symm.trans (congrArg c ht)) (congrArg (fun a=>a.2 w) ht)
  rw [hEq]
  exact (hc.comp P.contDiff).prodMk ((contDiff_apply ℝ (X×X) w).comp (contDiff_snd.comp P.contDiff))

end
end ColdStartV13.VisitStackAuxiliaryBPRawTriple
#print axioms ColdStartV13.VisitStackAuxiliaryBPRawTriple.actual

namespace ColdStartV13.VisitStackAuxiliaryBPRowViewContinuity
open Set MeasureTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitTerminalAllNodeTape (N)
open ColdStartV13.VisitTerminalRealizeInput (draw)
open ColdStartV13.VisitFiniteRayEnvelope (centerRay)
open ColdStartV13.VisitLocalActualRayEnvelope (actualW actualG rayPath)
open ColdStartV13.ComparisonTableTree (radius)
open ColdStartV13.VisitActualTraceSlots (physicalCount)
open ColdStartV13.VisitStackAuxiliaryCompactCoefficientLag (insertPair rowVec rowScalar)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M)
open ColdStartV13.VisitCoefficientLocalPiolaLift (direction)
open ColdStartV13.GaussianSobolev (basisDir)
open ColdStartV13.VisitFreshPiola (jac jac_eq_fibre)
open ColdStartV13.VisitFreshOutputEnergy (liftMap liftMap_apply liftMap_diff)
open ColdStartV13.VisitCoefficientLocalNativeLag (Matches logChart)
open ColdStartV13.VisitCoefficientLocalPiolaChart (times)
open ColdStartV13.VisitFreshActualPairChart (actual_pair_chart)
open scoped ContDiff
noncomputable section
variable {d h:ℕ}
local notation "X" => Space d
local notation "B" => X×X
local notation "Y" => X×B

/-- Analytic conclusions of the already verified actual zero terminal
lag chart, attached to the very same matched fibre by pointwise
equality (not a new version of the mark). -/
theorem fit_zero (C : Data d) {r : ℝ} (hr : 0<r) (hr1 : r≤1)
    (u : Icc (0:ℝ) 1) (θ : X→B≃ᵐB) (hθ : Matches C hr hr1 false u θ) :
    let ψ := fun y : Y=>θ y.1 y.2
    ContDiff ℝ 2 ψ ∧ (∀y,(jac ψ y).det≠0) ∧ ContDiff ℝ 2 (logChart C r false θ) := by
  intro ψ
  have hA : 90≤C.A := by have := C.hA; omega
  obtain ⟨e,ht,_,hψ,hjet⟩ := actual_pair_chart hA C.k16 rfl C.cut C.hk hr hr1
    C.hU C.hsc C.hlip C.x₀ C.hmode (times false u)
  have he : e=θ := by
    funext x
    apply MeasurableEquiv.ext
    funext z
    exact (ht x z).trans (hθ x z).symm
  subst e
  let g := VisitLocalLagTableEnergy.gain false C.q
  have hg : g^2+(0:ℝ)^2<1 := by norm_num [g,VisitLocalLagTableEnergy.gain]
  obtain ⟨e,ht,_,_,hj,_⟩ := VisitFreshLocalLogPrices.actual_local_prices hA C.k16 rfl
    C.cut C.hk hr hr1 C.hU C.hsc C.hlip C.x₀ C.hmode (times false u) hg
  have he : e=θ := by
    funext x
    apply MeasurableEquiv.ext
    funext z
    exact (ht x z).trans (hθ x z).symm
  subst e
  change ContDiff ℝ 2 (logChart C r false θ) at hj
  have hP : ContDiff ℝ 2 ψ := hψ.of_le (by simp)
  refine ⟨hP,fun y=>?_,hj⟩
  rw [jac_eq_fibre ψ (hP.differentiable (by decide)) y]
  exact (hjet y).2.1.ne'

/-- Continuity of the literal vector needed for the exact B_p
lintegral pullback, once its true physical raw triple is read. -/
theorem actual (C : Data d) (w : N C.p h) (g₁ g₂ : ℝ)
    (E : State d (M C.p h)≃State d (M C.p h)) (hE : Continuous E.symm)
    (θ : X→B≃ᵐB) (term : Bool) (raw : State d (M C.p h)→ℝ) (hRaw : ContDiff ℝ 2 raw)
    (hA : Continuous (fun x : State d (M C.p h)=>
      let t := draw g₁ g₂ (ColdStartV13.VisitTerminalFullArrayPack.pack C.p h d x)
      (centerRay C.frame g₁ g₂ w.val t,actualW w.val t,actualG g₁ g₂ w.val t))) :
    let r := radius C.q w.val.2.1 (rayPath w.val)
    let ψ := fun y : Y=>θ y.1 y.2
    ContDiff ℝ 2 ψ → (∀y,(jac ψ y).det≠0) → ContDiff ℝ 2 (logChart C r term θ) →
    Continuous (VisitStackAuxiliaryBPActualRowView.localView C w g₁ g₂ E θ term raw) := by
  intro r ψ hψ hJ hj
  let n := physicalCount C.p h+VisitStackAuxiliaryFullLabels.size C.p h
  let x := E.symm ∘ (ColdStartV13.VisitTerminalActualUpperLaw.unpack (d:=d) (m:=n))
  let a := (fun x : State d (M C.p h)=>
      let t := draw g₁ g₂ (ColdStartV13.VisitTerminalFullArrayPack.pack C.p h d x)
      (centerRay C.frame g₁ g₂ w.val t,actualW w.val t,actualG g₁ g₂ w.val t)) ∘ x
  let P := (ContinuousLinearMap.inr ℝ X (ArraySpace (M C.p h) d)).comp (insertPair w)
  let R := (ContinuousLinearMap.compL ℝ B (State d (M C.p h)) ℝ).flip P
  have cX : Continuous x := hE.comp (ColdStartV13.VisitTerminalActualUpperLaw.equiv d n).symm.continuous
  have cA : Continuous a := hA.comp cX
  have cJ : Continuous (fun z=>(fderiv ℝ (logChart C r term θ)) (a z)) :=
    (hj.continuous_fderiv (by norm_num)).comp cA
  have cL : Continuous (fun z=>liftMap ψ (a z)) :=
    (liftMap_diff ψ hψ hJ).continuous.comp cA
  have cR : Continuous (fun z=>R (fderiv ℝ raw (x z))) :=
    R.continuous.comp ((hRaw.continuous_fderiv (by norm_num)).comp cX)
  change Continuous (fun z=>WithLp.toLp 2 (rowScalar C r term θ (a z) (R (fderiv ℝ raw (x z)))))
  apply (PiLp.continuous_toLp 2 (fun _ : Option Bool×Fin d=>ℝ)).comp
  apply continuous_pi
  intro i
  let v := direction r (basisDir i)
  have cV : Continuous (fun z=>liftMap ψ (a z) v) := cL.clm_apply continuous_const
  exact (cJ.clm_apply cV).add (cR.clm_apply (cV.snd.sub continuous_const))

end
end ColdStartV13.VisitStackAuxiliaryBPRowViewContinuity
#print axioms ColdStartV13.VisitStackAuxiliaryBPRowViewContinuity.fit_zero
#print axioms ColdStartV13.VisitStackAuxiliaryBPRowViewContinuity.actual

namespace ColdStartV13.VisitStackAuxiliaryBPActualLocalContinuous
open Set MeasureTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitComplementDensity ColdStartV13.VisitJointPhaseWhite
open ColdStartV13.VisitAmbientGainPDE (mid)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitTerminalAllNodeTape (N)
open ColdStartV13.VisitLocalActualRayEnvelope (rayPath)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M)
open ColdStartV13.VisitStackAuxiliaryBPNativeRawCovector (rel form)
open ColdStartV13.ComparisonTableTree (radius radius_bounds)
open ColdStartV13.VisitCoefficientLocalNativeLag (Matches)
open scoped ContDiff
noncomputable section
variable {d m h : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace m d

/-- The relative log gradient used in the actual physical local
source is continuously differentiable for the same selected k. -/
theorem raw (J : X→ℝ) (hJ : ContDiff ℝ 2 J)
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀z,0<k z) (b : Fin m→ℝ) :
    ContDiff ℝ 2 (rel J k b) := by
  rw [funext (form J k hkP b)]
  let Q := lift (d:=d) b
  let L := (WithLp.prodContinuousLinearEquiv 2 ℝ X X).symm
  have hM : ContDiff ℝ 2 (mid k) := (hk.log (fun y=>(hkP y).ne')).comp L.contDiff
  have hStd : ContDiff ℝ 2 (fun x : X=>Real.log (stdDensity x)) :=
    stdDensity_contDiff.log (fun x=>(stdDensity_pos x).ne')
  exact ((hStd.comp contDiff_fst).add (hJ.comp contDiff_fst)).add
    (hM.comp (contDiff_fst.prodMk (Q.adjoint.contDiff.comp contDiff_snd)))

/-- Same-chart physical mark bump used in the actual noisy endpoint
row price, with every analytic premise fixed by native smoothness
and the literal zero-gain matched row. -/
theorem actual (C : Data d) (hh : h≤C.k) (w : N C.p h) (g₁ g₂ : ℝ)
    (E : State d (M C.p h)≃State d (M C.p h)) (hE : Continuous E.symm)
    (θ : X→(X×X)≃ᵐ(X×X)) (u : Icc (0:ℝ) 1)
    (J : X→ℝ) (hJ : ContDiff ℝ 2 J) (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k)
    (hkP : ∀z,0<k z) (b : Fin (M C.p h)→ℝ) :
    let hr := radius_bounds C.frame.q_pos C.frame.q_ceil w.val.2.1 (rayPath w.val)
    Matches C hr.1 hr.2 false u θ →
    Continuous (VisitStackAuxiliaryBPActualRowView.localView C w g₁ g₂ E θ false (rel J k b)) := by
  intro hr hθ
  obtain ⟨hψ,hD,hj⟩ := VisitStackAuxiliaryBPRowViewContinuity.fit_zero C hr.1 hr.2 u θ hθ
  exact VisitStackAuxiliaryBPRowViewContinuity.actual C w g₁ g₂ E hE θ false (rel J k b)
    (raw J hJ k hk hkP b) (VisitStackAuxiliaryBPRawTriple.actual C hh w g₁ g₂).continuous hψ hD hj

end
end ColdStartV13.VisitStackAuxiliaryBPActualLocalContinuous
#print axioms ColdStartV13.VisitStackAuxiliaryBPActualLocalContinuous.raw
#print axioms ColdStartV13.VisitStackAuxiliaryBPActualLocalContinuous.actual
