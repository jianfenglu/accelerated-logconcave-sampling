import ColdStartV13.VisitInitialEntropyActualFTC
import ColdStartV13.VisitInitialEntropySignDonors
import ColdStartV13.VisitInitialEntropyInitialSignedSetup
import ColdStartV13.VisitInitialEntropyMaterialSplit

namespace ColdStartV13.VisitInitialEntropyInitialSigned
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitController
open ColdStartV13.VisitTerminalAllLabels
open ColdStartV13.VisitInitialReferencePDE ColdStartV13.VisitInitialEntropyMaterial
open ColdStartV13.VisitInitialPhysicalFields ColdStartV13.VisitTimeChartJacobi
open ColdStartV13.VisitInitialOutputMarkedEnergy ColdStartV13.VisitLiteralTimeVelocity
open ColdStartV13.VisitActualMovingChartControls ColdStartV13.VisitMovingChartControls
open ColdStartV13.VisitInitialEntropyLiteralSlot ColdStartV13.VisitInitialRawLikelihoodUnique
open ColdStartV13.VisitInitialActualRawMarkPrice ColdStartV13.VisitInitialRawForceIntegrable
open ColdStartV13.VisitInitialRawForceContinuity ColdStartV13.VisitInitialEntropySelectedBounds
open ColdStartV13.VisitInitialEntropyMaterialSplit ColdStartV13.VisitInitialRawMarkDerivative
open ColdStartV13.VisitInitialSignedPairFTC
open ColdStartV13.VisitDensityRatioCalculus
open ColdStartV13.VisitAmbientGainPDE (raw raw_jets)
open ColdStartV13.VisitReducedArrayGainGeometry ColdStartV13.VisitReducedInitialRow
open ColdStartV13.VisitSparePhysical ColdStartV13.VisitSubarrayCoordinates
open ColdStartV13.VisitOuterArithmetic ColdStartV13.VisitActualMixedArrayDensity
open ColdStartV13.VisitComplementDensity ColdStartV13.VisitGaussianArrayLikelihood ColdStartV13.VisitRawLogPrice
open ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitNativeObservedMoment ColdStartV13.VisitObservedPhaseWhite
open ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitMovingRelativeNativeScore ColdStartV13.VisitRelativePairUniform
open ColdStartV13.VisitRelativePairAdjoint ColdStartV13.VisitEulerianDensityPair
open ColdStartV13.VisitChartContinuity ColdStartV13.VisitFiniteSparePair
open ColdStartV13.VisitGrid ColdStartV13.ComparisonTableTree ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.ComparisonTableBounds ColdStartV13.GainActualForwardClock
open ColdStartV13.GibbsCurvature ColdStartV13.FisherHeatPointwise ColdStartV13.RelativeDeBruijn
open ColdStartV13.ExponentialSquareMoment
open scoped ENNReal RealInnerProductSpace
noncomputable section

variable {d h : ℕ}
local notation "X" => Space d
local notation "Wn" => VisitTerminalAllLabels.size

set_option maxHeartbeats 650000 in
/-- Exact native initial signed entropy endpoint after one sampled original
length and precision. The signed leading term is the true C* derivative
and the error is the literal full raw hhat dot Delta product plus the
original, quantitatively proved Neumann remainder. -/
theorem actual (C : Data d) (depth : ℕ) {ξ : ℝ} (hξ : 0<ξ)
    (history : ℕ→ℝ×ℝ) (jstep time : ℕ) (g₁ g₂ : ℝ) {p : ℝ}
    (hp : 10≤p) (hpMax : p≤100*(C.L:ℝ)+10)
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀y,0<k y)
    (hK : (momentumObservedLaw (phaseLaw C.frame depth ξ history (jstep+1))
      (precisionGain p) (√(1-(precisionGain p)^2))).map (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) k) :
    let n := (paddedRows C.p (h+1) (Wn C.p h) g₁ g₂).length
    let M := State d (n+1)
    let R := lift (d:=d) (basis (0:Fin (n+1)))
    let a := paddedCoeff C.p (h+1) (Wn C.p h) g₁ g₂
    let b := observedColumn (spareCompletion a) (Fin.last n) (precisionGain p)
    let ζ : Fin n→ℝ := fun _=>1
    let sl := sampleLength (1/16) g₁ g₂
    let T := chartT C.frame C.p1 R
    let P := gibbs (scaledPotential C.U C.a)
    let μ := rawLaw C.frame depth ξ history jstep (h+1) (Wn C.p h) time g₁ g₂ (paths C.p h) ζ p
    let α := coeff a ζ p
    ∃ e : ℝ→M≃M,
      (∀t∈IntTime,∀y,e t y=T (t,y)) ∧
      let L := fun y : ℝ×M=>Real.log (obs (e y.1) (raw k b) y.2)-Real.log (rdens P R y.1 y.2)
      let B := fun r=>initVel (logDensity P (1-r^2)) R r
      let V := fun r y=>adv T (e r) r y-B r y
      let D := fun r=>∫ y,∑ i : Fin d,post (rdens P R r) (slice L r) (B r) (V r)
        (Xdir n i) 0 (α • Sdir n i) 0 y ∂μ.map (fun y=>T (r,y))
      let Q := sl*(∫ r in (0:ℝ)..(1/2),(initialCDF C.p r-r)*D r)
      ENNReal.ofReal |(∫ y,j P R T (1/2) y ∂μ)-Q|≤
        (∫⁻ t in Ioc (0:ℝ) (1/2),∫⁻ y,literalSlot C t y.1 sl (readBlock 0 y.2)
          (rawZ k p b y) ∂μ) + ENNReal.ofReal (sl^2*(Precision.ε₀ C.A C.k)^4) := by
  intro n M R a b ζ sl T P μ α
  classical
  have hA : 90≤C.A := by have := C.hA; omega
  let : IsProbabilityMeasure P := gibbs_probability (scaled_integrable C.pars.1
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le C.hk)) C.hsc
      C.hU.continuous C.x₀ C.hmode))
  let hpaths := paths_inj C.p h
  have hζ₀ (i : Fin n) : 0≤ζ i := zero_le_one
  have hζ₁ (i : Fin n) : ζ i≤1 := le_rfl
  have hRed : reduced a ζ=a := by
    funext i
    change (1:ℝ)*a i=a i
    exact one_mul _
  let b₀ : Fin (n+1)→ℝ := observedColumn (spareCompletion (reduced a ζ)) (Fin.last n) (precisionGain p)
  have hb₀ : b₀=b := congrArg (fun e=>observedColumn (spareCompletion e) (Fin.last n) (precisionGain p)) hRed
  obtain ⟨e,he,hf,hμ,hLead⟩ :=
    VisitInitialEntropyInitialSignedSetup.actual (h:=h) C depth hξ history jstep time g₁ g₂ hp hpMax k hk hkP hK
  let f := raw k b
  change RatioTwo f at hf
  change μ=densityLaw (vol d (n+1)) f at hμ
  have hμk₀ : μ=densityLaw (vol d (n+1)) (raw k b₀) := hb₀.symm ▸ hμ
  let m := vol d (n+1)
  let : m.IsAddHaarMeasure := by unfold m vol; infer_instance
  have hR : R.adjoint.comp R=ContinuousLinearMap.id ℝ X :=
    lift_isometry _ (basis_unit (0:Fin (n+1)))
  have hMo : HasMoment μ := actual_raw_moment C.frame depth hξ history jstep
    (h+1) (Wn C.p h) time C.p1 g₁ g₂ (paths C.p h) hpaths ζ hζ₀ hζ₁ hp
  let : IsFiniteMeasure μ := finite_of_moment hMo
  have hMf : HasMoment (densityLaw m f) := hμ ▸ hMo
  have hC := VisitActualMovingChartControls.actual hA C.k16 rfl C.cut C.hk C.hsc C.hU C.hlip C.x₀ C.hmode R hR
    (fun t : IntTime=>e t.val) (fun t=>he t.val t.property)
  obtain ⟨f',e',hf',hμ',he',hEnd⟩ := VisitInitialEntropyActualFTC.actual hA C.k16 rfl C.cut
    C.hk C.hsc C.hU C.hlip C.x₀ C.hmode depth hξ history jstep
    (h+1) (Wn C.p h) time g₁ g₂ (paths C.p h) hpaths ζ hζ₀ hζ₁ hp
  have hf'Eq : f'=f :=
    density_unique m f' f hf'.smooth.continuous hf.smooth.continuous
      (fun y=>(hf'.pos y).le) (fun y=>(hf.pos y).le) (hμ'.symm.trans hμ)
  subst f'
  have heEq (t : ℝ) (ht : t∈IntTime) : e' t=e t := by
    apply Equiv.ext
    intro y
    exact (he' t ht y).trans (he t ht y).symm
  let L := fun y : ℝ×M=>Real.log (obs (e y.1) (raw k b) y.2)-Real.log (rdens P R y.1 y.2)
  let B := fun r=>initVel (logDensity P (1-r^2)) R r
  let V := fun r y=>adv T (e r) r y-B r y
  let D := fun r=>∫ y,∑ i : Fin d,post (rdens P R r) (slice L r) (B r) (V r)
    (Xdir n i) 0 (α • Sdir n i) 0 y ∂μ.map (fun y=>T (r,y))
  let Q := sl*(∫ r in (0:ℝ)..(1/2),(initialCDF C.p r-r)*D r)
  let F := fun t (y : M)=>fderiv ℝ (fun z=>Real.log (obs (e t) f z/rdens P R t z)) (e t y) (V t (e t y))
  let z := rawZ k p b
  let G := fun t (y : M)=>sl*inner ℝ (z y)
    (Fout C.frame t y.1 (R.adjoint y.2)-fitted C.frame C.p1 t y.1 (R.adjoint y.2))
  have hFM (t : ℝ) (ht : t∈IntTime) :
      Integrable (F t) μ ∧
      (∫ y,fderiv ℝ (fun z=>Real.log (obs (e t) f z/rdens P R t z)) y (V t y) ∂μ.map (e t))=
        ∫ y,F t y ∂μ := by
    rw [hμ]
    exact VisitInitialEntropyScoreMoment.actual P R hR T e hC f hf hMf t ht
  have hFEq (t : ℝ) (ht : t∈Ioo (0:ℝ) (1/2)) :
      (∫ y,fderiv ℝ (fun z=>Real.log (obs (e' t) f z/rdens P R t z)) y
        (adv T (e' t) t y-B t y) ∂μ.map (e' t))=∫ y,F t y ∂μ := by
    rw [heEq t ht]
    exact (hFM t ht).2
  have hFI : IntervalIntegrable (fun t=>∫ y,F t y ∂μ) volume 0 (1/2) := by
    apply hEnd.1.congr_uIoo
    rw [uIoo_of_le (by norm_num : (0:ℝ)≤1/2)]
    exact hFEq
  have hA' : (∫ y,j P R T (1/2) y ∂μ)=∫ t in (0:ℝ)..(1/2),∫ y,F t y ∂μ :=
    hEnd.2.trans (intervalIntegral.integral_congr_Ioo_of_le (by norm_num) hFEq)
  have hZ : VisitJetPolyPrice.Jet z := by
    have hh := VisitInitialActualRawMarkPrice.actual
      (grid:=C.p) (H:=h+1) (nw:=Wn C.p h) g₁ g₂ C.p1 ζ hζ₀ hζ₁ hp k hk hkP P f hf
      (hμ.symm.trans hμk₀)
    have hj : VisitJetPolyPrice.Jet (rawZ k p b₀) := hh.1
    change VisitJetPolyPrice.Jet (rawZ k p b)
    rw [←hb₀]
    exact hj
  obtain ⟨hFC,hFF⟩ := VisitInitialRawForceContinuity.actual hA C.k16 rfl C.cut
    C.hk C.hsc C.hU C.hlip C.x₀ C.hmode R hR e he
  obtain ⟨hFP,hFN,_⟩ := VisitInitialRawForceIntegrable.actual μ hMo C.frame R k p b hZ hFC hFF
  obtain ⟨_,hGM,hGI⟩ := VisitInitialEntropyLeadingMoment.actual μ C.frame C.p1 R z hFP hFN
  have hGM' (t : ℝ) (ht : t∈Ioo (0:ℝ) (1/2)) : Integrable (G t) μ := by
    simpa only [G,inner_sub_right] using (hGM t ⟨ht.1.le,ht.2.le⟩).const_mul sl
  have hGI' : IntervalIntegrable (fun t=>∫ y,G t y ∂μ) volume 0 (1/2) := by
    simpa only [G,inner_sub_right,integral_const_mul] using hGI.const_mul sl
  have hSigned' : |(∫ t in (0:ℝ)..(1/2),∫ y,G t y ∂μ)-Q|≤
      sl^2*(Precision.ε₀ C.A C.k)^4 := by
    rw [show (fun t=>∫ y,G t y ∂μ)=(fun t=>sl*∫ y,inner ℝ (z y)
      (Fout C.frame t y.1 (R.adjoint y.2)-fitted C.frame C.p1 t y.1 (R.adjoint y.2)) ∂μ)
      from funext (fun t=>integral_const_mul _ _),intervalIntegral.integral_const_mul]
    exact hLead
  let H := fun t (y : M)=>literalSlot C t y.1 sl (readBlock 0 y.2) (z y)
  have hFH (t : ℝ) (ht : t∈Ioo (0:ℝ) (1/2)) (y : M) :
      H t y=ENNReal.ofReal |F t y-G t y| := by
    have hh : ENNReal.ofReal |F t y-G t y|=H t y :=
      VisitInitialEntropyMaterialSplit.actual (h:=h) C g₁ g₂ hp ht k hk hkP (e t) (he t ht) y
    exact hh.symm
  exact ⟨e,he,VisitInitialEntropySignedError.actual μ F G _ Q _ (fun t ht=>(hFM t ht).1)
    hGM' hFI hGI' hA' hSigned' H hFH⟩

#print axioms actual
end
end ColdStartV13.VisitInitialEntropyInitialSigned
