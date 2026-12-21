import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808SignedQRootOnlyPush
import ColdStartV13.VisitEdropInitialSignedExact
import ColdStartV13.VisitEdropInitialLeadingProjection
import ColdStartV13.VisitEdropInitialRawConditional
import ColdStartV13.VisitInitialEntropySignedWitnessCompare

/-! Fix the original active-root path without changing Q. The proof reads the
signed clock on the original reduced padded chart and matches the actual
force and trace through the exact two-read law. No derivative estimate or
length/precision interchange is invoked here. -/
namespace ColdStartV13.V0808SignedQRootOnlyClock
open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace
open VisitArrayConditioning VisitNativeAncestralDensity VisitJointPhaseWhite
open VisitEdropInitialSignedSetup VisitEdropInitialActualGeometry
open VisitEdropInitialCompactRawMean VisitEdropInitialCompactSigned
open VisitEdropInitialRawConditional
open VisitInitialSignedPairFTC VisitActualMovingChartControls
open VisitAmbientGainPDE (raw raw_jets)
open VisitEdropInitialConditionalMarks (sourceZ)
open VisitInitialRawMarkDerivative (rawZ)
open VisitActualNativeMomentumEnergy (rawRead)
open VisitInitialSignedNeumann (sourceQ signedFejer)
open VisitDensityRatioCalculus (RatioTwo)
open VisitRawLogPrice (density_unique)
open VisitTerminalAllLabels VisitFiniteSparePair V0808InitialRootReadLaw
open V0808SignedQRootOnlyPush (column observed source)
open RelativeDeBruijn (densityLaw)
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d

def pairCoeff (q : Setup d h) : ℝ := VisitFiniteSparePair.coeff q.a onlyRoot q.w

def signed (q : Setup d h) (k : Joint X → ℝ) (e : ℝ → q.M ≃ q.M) : ℝ :=
  VisitInitialEntropySignedWitnessCompare.signedQ q.C.p (source q) q.ref q.root q.chart (pairCoeff q) q.length (observed q) k e

private theorem root_coeff_bounds (q : Setup d h) (i : Fin q.n) :
    0 ≤ @onlyRoot q.n i ∧ @onlyRoot q.n i ≤ 1 := by
  unfold onlyRoot
  split_ifs <;> norm_num

private def forceRate (q : Setup d h) (k : Joint X → ℝ) (t : ℝ) : ℝ :=
  ∫ y : q.M, inner ℝ (rawZ k q.w (observed q) y)
    (VisitInitialOutputMarkedEnergy.Fout q.C.frame t y.1 (q.root.adjoint y.2)) ∂source q

private def traceRate (q : Setup d h) (t : ℝ) : ℝ :=
  ∫ y : q.M, VisitInitialPhysicalPrefix.contraction (sourceQ q.phase q.w (rawRead (observed q) y))
      (VisitInitialCanonicalTail.canonicalRootK
        (fderiv ℝ (VisitInitialOutputMarkedEnergy.B q.C.frame t y.1) (q.root.adjoint y.2)-1)
        (fderiv ℝ (fun x=>VisitInitialOutputMarkedEnergy.B q.C.frame t x (q.root.adjoint y.2)) y.1))
    ∂source q

private def leadingRoot (q : Setup d h) (k : Joint X → ℝ) : ℝ :=
  q.length * signedFejer q.C.p (forceRate q k) +
    q.length^2 * signedFejer q.C.p (traceRate q)

private def gaugeRoot (q : Setup d h) (f : q.M → ℝ) (e : ℝ → q.M ≃ q.M) : ℝ :=
  let L := fun y : ℝ × q.M =>
    Real.log (VisitChartContinuity.obs (e y.1) f y.2) -
      Real.log (VisitInitialReferencePDE.rdens q.ref q.root y.1 y.2)
  let B₀ := fun r => VisitInitialReferencePDE.initVel
    (FisherHeatPointwise.logDensity q.ref (1-r^2)) q.root r
  let V := fun r y => VisitTimeChartJacobi.adv q.chart (e r) r y - B₀ r y
  let D := fun r => ∫ y, ∑ i : Fin d, VisitRelativePairAdjoint.post
    (VisitInitialReferencePDE.rdens q.ref q.root r) (VisitEulerianDensityPair.slice L r)
    (B₀ r) (V r) (Xdir q.n i) 0 (pairCoeff q • Sdir q.n i) 0 y
      ∂(source q).map (fun y=>q.chart (r,y))
  q.length * (∫ r in (0:ℝ)..(1/2), (initialCDF q.C.p r-r) * D r)

private theorem gauge_witness (q : Setup d h) (hξ : 0 < q.ξ) (hw : 10 ≤ q.w) :
    ∃ (k : Joint X → ℝ) (e : ℝ → q.M ≃ q.M),
      ContDiff ℝ 2 k ∧ (∀ z, 0 < k z) ∧
      (∀ t ∈ IntTime, ∀ y, e t y = q.chart (t,y)) ∧
      source q = densityLaw (vol d (q.n+1)) (raw k (observed q)) ∧
      signed q k e = leadingRoot q k := by
  have hA : 90 ≤ q.C.A := by have := q.C.hA; omega
  have hζRoot : @onlyRoot q.n ⟨0, by simp [Setup.n,VisitReducedInitialRow.paddedRows]⟩ = 1 := rfl
  obtain ⟨e,f,k,hf,hμ,hRaw,hk,hPos,he,hSigned⟩ :=
    VisitEdropInitialSignedExact.actual hA q.C.k16 rfl q.C.cut
      q.C.hk q.C.hsc q.C.hU q.C.hlip q.C.x₀ q.C.hmode q.depth hξ q.history q.jstep
      (h+1) q.nw q.time q.g₁ q.g₂ (paths q.C.p h) (paths_inj q.C.p h)
      onlyRoot (fun j=>(root_coeff_bounds q j).1) (fun j=>(root_coeff_bounds q j).2) hζRoot hw
  let m : Measure q.M := vol d (q.n+1)
  let : m.IsAddHaarMeasure := by dsimp [m,vol]; infer_instance
  have hμf : source q = densityLaw m f := hμ
  have hμk : source q = densityLaw m (raw k (observed q)) := hRaw
  obtain ⟨hRc,hRp⟩ := raw_jets k hk hPos (observed q)
  have hfEq : f = raw k (observed q) := density_unique m f _
    hf.smooth.continuous hRc.continuous (fun y=>(hf.pos y).le) (fun y=>(hRp y).le)
    (hμf.symm.trans hμk)
  have hGauge : gaugeRoot q f e = leadingRoot q k := hSigned
  have hGauge' : gaugeRoot q (raw k (observed q)) e = leadingRoot q k :=
    (congrArg (fun f' : q.M → ℝ => gaugeRoot q f' e) hfEq).symm.trans hGauge
  exact ⟨k,e,hk,hPos,he,hμk,hGauge'⟩

private theorem compact_leading (q : Setup d h) (hξ : 0 < q.ξ) (hw : 10 ≤ q.w)
    (k : Joint X → ℝ)
    (hz : ∀ᵐ y ∂source q, rawZ k q.w (observed q) y =
      sourceZ q.phase q.w (rawRead (observed q) y)) :
    leadingRoot q k = VisitEdropInitialCompactSigned.value (h:=h)
      q.C.frame q.phase (q.length,q.w) := by
  have hRead : (source q).map (rawRead₀ (observed q)) =
      VisitEdropInitialCompactPhase.push (p:=q.C.p) (h:=h) q.phase q.length q.w := by
    have hOnly : (source q).map (rawRead₀ (observed q)) = q.law.map (rawRead₀ q.b) :=
      V0808SignedQRootOnlyPush.actual q hξ hw
    exact hOnly.trans
      (VisitEdropInitialCompactPhase.actual (h:=h) q.C q.depth hξ q.history q.jstep q.time q.g₁ q.g₂ hw)
  obtain ⟨hF,hG⟩ := VisitEdropInitialActualGeometry.actual q.C
  have hExact := VisitEdropInitialCompactRawMean.signed (h:=h) q.C.frame q.C.p1 q.phase
    hF hG (source q) q.length q.w hw (observed q) k hRead hz
  have hFr : (fun t : ℝ => ∫ y, rawForce q.C.frame k q.w (observed q) t y ∂source q) =
      forceRate q k := by
    unfold forceRate
    funext t
    apply integral_congr_ae (ae_of_all _ (fun y => ?_))
    simp only [rawForce, q.root_read y]
  have hTr : (fun t : ℝ => ∫ y, rawTrace q.C.frame q.phase q.w (observed q) t y ∂source q) =
      traceRate q := by
    unfold traceRate
    funext t
    apply integral_congr_ae (ae_of_all _ (fun y => ?_))
    simp only [rawTrace, q.root_read y]
  rw [hFr,hTr] at hExact
  exact hExact.symm

theorem witness (q : Setup d h) (hξ : 0 < q.ξ) (hw : 10 ≤ q.w) :
    ∃ (k : Joint X → ℝ) (e : ℝ → q.M ≃ q.M),
      ContDiff ℝ 2 k ∧ (∀ z,0<k z) ∧ q.good k ∧
      (∀ t ∈ IntTime, ∀ y, e t y = q.chart (t,y)) ∧
      signed q k e = VisitEdropInitialCompactSigned.value (h:=h)
        q.C.frame q.phase (q.length,q.w) := by
  obtain ⟨k,e,hk,hPos,he,hRaw,hSigned⟩ := gauge_witness q hξ hw
  obtain ⟨hK,_,hZ⟩ := VisitEdropInitialRawConditional.actual q.C.frame q.depth hξ q.history q.jstep
    (h+1) q.nw q.time q.C.p1 q.g₁ q.g₂ (paths q.C.p h) (paths_inj q.C.p h)
    onlyRoot (fun j=>(root_coeff_bounds q j).1) (fun j=>(root_coeff_bounds q j).2)
    hw k hk hPos hRaw
  exact ⟨k,e,hk,hPos,hK,he,hSigned.trans (compact_leading q hξ hw k hZ)⟩

/-- In particular use the canonical jointly measured old likelihood and the
closed chart already selected by the physical time derivative proof. -/
theorem actual (q : Setup d h) (hξ : 0 < q.ξ) (hw : 10 ≤ q.w)
    (k : Joint X → ℝ) (hk : ContDiff ℝ 2 k) (hp : ∀ z,0<k z) (hK : q.good k)
    (e : ℝ → q.M ≃ q.M) (he : ∀ t ∈ IntTime, ∀ y, e t y = q.chart (t,y)) :
    signed q k e = VisitEdropInitialCompactSigned.value (h:=h)
      q.C.frame q.phase (q.length,q.w) := by
  obtain ⟨k',e',hk',hp',hK',he',hS⟩ := witness q hξ hw
  have hEq : densityLaw (stdGaussian (Joint X)) k = densityLaw (stdGaussian (Joint X)) k' := by
    unfold Setup.good at hK hK'
    exact hK.symm.trans hK'
  have h : signed q k e = signed q k' e' :=
    VisitInitialEntropySignedWitnessCompare.same q.C.p (source q) q.ref q.root
    q.chart (pairCoeff q) q.length (observed q) k k' hk.continuous hk'.continuous
    (fun z => (hp z).le) (fun z => (hp' z).le) hEq e e' he he'
  exact h.trans hS

end
end ColdStartV13.V0808SignedQRootOnlyClock
#assert_standard_axioms ColdStartV13.V0808SignedQRootOnlyClock.witness
#assert_standard_axioms ColdStartV13.V0808SignedQRootOnlyClock.actual
#print axioms ColdStartV13.V0808SignedQRootOnlyClock.actual
