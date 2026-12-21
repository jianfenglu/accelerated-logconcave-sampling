import ColdStartV13.V0903SeedGaussianFibre
import ColdStartV13.V0903SeedGaussianTape
import ColdStartV13.V0903SeedGaussianAggregation
import ColdStartV13.VisitCoefficientActualLocalOrigin
import ColdStartV13.VisitImpulseNativeCompactDefectMeas

/-! One literal original compact initial local row. The fresh law is
the Gaussian seed on the actual retained tape, the original centre is
frozen during the W/G splice, and the signed defect is charged by the
exact radius-scaled lag mark. No upper bound on a successor law is used. -/
namespace ColdStartV13.V0903SeedLocalGaussianRow
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap WithLp
open ClockScheduledHstarPrice ClockScheduledTableAddresses
open VisitArrayConditioning ComparisonTableTree ComparisonPhysicalDraws
open ClockScheduledRetainedColumn VisitCoefficientRetainedRows
open VisitCoefficientPhysicalPath VisitCoefficientJointHessianPrice
open VisitCoefficientLocalEndpoint VisitCoefficientLocalBarePoint
open VisitCoefficientMaterialAdjoint
open VisitCoefficientLocalZeroFibre VisitCoefficientZeroLaw
open VisitCoefficientFreshPhysicalCenter VisitCoefficientPhysicalDyadic
open VisitCoefficientEarlierCenters VisitCoefficientReadJets RetainedWarmLikelihood
open VisitImpulseNativeLagBill VisitImpulseNativeLagEnergy VisitImpulseNativeLagFixture
open VisitImpulseNativeNonzeroAdjoint VisitImpulseScheduledFibrePrice
open VisitImpulseNativeStaticPhaseLog VisitImpulseNativeTrueAvRead
open LocalZeroGainRN LocalZeroGainBlock LocalZeroGainCoordinates
open VisitImpulseCompactObservedRaw (castArray)
open VisitImpulseCompactClockReads (compactState)
open VisitImpulseNativeCompactDefectRead (rawDefect)
open VisitTerminalAllNodeTape (N)
open VisitTerminalFullArrayPack (M)
open VisitSubarrayCoordinates (keep)
open VisitImpulseTreeRestriction (select)
open V0903SeedGaussianTape
open private standard_ell_zero from ColdStartV13.VisitFullMomentumHeatScore
open scoped ENNReal ContDiff
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d
local notation "γ" => stdGaussian X
local notation "B" => X×X
local notation "Y" => VisitImpulseNativeTypedCovector.Raw
local notation "ε" => Precision.ε₀

private theorem force_smooth (C : Data d) (t : ℝ) (ht : 0<t) (n : ℕ) :
    ContDiff ℝ (n:ℕ∞ω) (C.frame.force t) := by
  have hAA : 90≤C.A := by have := C.hA;omega
  have hf : C.frame.force=fun t=>ForceMixing.meanForce
      (GibbsCurvature.gibbs (GibbsCurvature.scaledPotential C.U C.a))
        (GibbsCurvature.scaledPotential C.U C.a) t := by
    unfold Data.frame ScheduledComparisonLaw.posteriorFrame ComparisonTableBounds.scheduledFrame
    generalize ComparisonTableBounds.scheduled_row_inputs hAA C.k16 rfl C.cut=hD
    rcases hD with ⟨_,_,_,_,_,_,_⟩
    rfl
  have ha : 0<C.a := by unfold Data.a; exact Precision.a_pos (by have := C.k16;omega)
  rw [hf]
  exact ClockTableHessian.actual_physical_force_smooth C.hk ha C.hU C.hsc C.hlip C.x₀ C.hmode t ht n

def clock (C : Data d) : C.ClockChoice := fun _ _=>⟨1,by norm_num⟩

private theorem zero_momentum (C : Data d) (i : Root C.p) (a : Prefix C.p C.H) (y : Y C) :
    pA (γ) β (e C) (nodeSlot C i a) y = 0 := by
  have hz : ell (γ) β = 0 := funext (standard_ell_zero gain_spec.2.2)
  simp [pA,z,hz]

set_option maxHeartbeats 800000 in
private theorem seed_mark (C : Data d) (x : X) (i : Root C.p) (a : Prefix C.p C.H)
    (y : Y C) (v : B) :
    let l := List.ofFn a.2
    let r := radius C.q i.val l
    let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val l
    let c := center C.frame x i.val l y
    let Θ := fun w=>phi0 C.frame hr.1 hr.2 1 (c,w)
    ENNReal.ofReal
      (‖r⁻¹ • (hhatCLM Θ 0 v).comp (prodContinuousLinearEquiv 2 ℝ X X).toContinuousLinearMap‖^2) ≤
      ENNReal.ofReal (∑k,(gaussianE C (clock C) i a false .lag c v.1 v.2 k)^2) := by
  intro l r hr c Θ
  let u := clock C
  let j := nodeSlot C i a
  let y' := double j v.1 v.2 y
  have hAA : 90≤C.A := by have := C.hA;omega
  have hh := scheduled hAA C.k16 rfl C.cut C.hk hr.1 hr.2 C.hU C.hsc C.hlip C.x₀ C.hmode
  have hs := hh.2.2 (u i a) (u i a).property
  let θ := fun x' => (fibreHomeomorph C.frame hr.1 hr.2 (u i a) hs hh.1 x').toMeasurableEquiv
  have hθ (x' : X) (z : B) : θ x' z=phi0 C.frame hr.1 hr.2 (u i a) (x',z) :=
    fibreHomeomorph_apply C.frame hr.1 hr.2 (u i a) hs hh.1 x' z
  have hF (t : ℝ) (ht : 0<t) (_ht' : t≤1) : ContDiff ℝ 2 (C.frame.force t) :=
    force_smooth C t ht 2
  obtain ⟨hΘ,A,hA,_,_⟩ := VisitImpulseFibreInverse.native_local C.frame hr.1 hr.2 (u i a) hs hh.1 hF c v
  obtain ⟨hCenter,hW,hG⟩ := VisitCoefficientZeroLaw.values C x i a v.1 v.2 y
  change center C.frame x i.val l y'=c at hCenter
  change readBlock (noise j).castSucc y'=v.1 at hW
  change readBlock (active j).castSucc y'=v.2 at hG
  apply ENNReal.ofReal_le_ofReal
  apply bound (hhatCLM Θ 0 v) r
  intro b k
  let w := (VisitCoefficientLocalPiolaLift.direction r (GaussianSobolev.basisDir
    ((some b,k):Option Bool×Fin d))).2
  have hOne : full (gain 10) (localRetained (ζ C) j 0 1) = e C := local_e C i a 1
  have hZero : full (gain 10) (localRetained (ζ C) j 0 0) = e C := local_e C i a 0
  let B₀ := nativeBare C u i a false .lag x (some b,k)
  let N₀ := localN C u x i a false .lag (some b,k)
  have hLeft := refreshed C (γ) x u i a false .lag (ζ C) (s:=0) (p:=10) le_rfl
    (some b,k) v.1 v.2 y
  change residual (γ) β (full (gain 10) (localRetained (ζ C) j 0 0)) B₀ N₀ y' =
    gaussianE C u i a false .lag c v.1 v.2 (some b,k) at hLeft
  have hRight := array_coordinate C u (γ) x i a (ζ C) (s:=0) (p:=10) le_rfl y' b k θ hθ
  change residual (γ) β (full (gain 10) (localRetained (ζ C) j 0 1)) B₀ N₀ y' =
    hhat (fun z=>phi0 C.frame hr.1 hr.2 1 (center C.frame x i.val l y',z))
     (pA (γ) β (full (gain 10) (localRetained (ζ C) j 0 1)) j y')
      (readBlock (noise j).castSucc y',readBlock (active j).castSucc y') w at hRight
  rw [hZero] at hLeft
  rw [hOne,hCenter,hW,hG,zero_momentum C i a y'] at hRight
  exact hLeft.symm.trans (hRight.trans (covector Θ 0 v w hΘ.contDiffAt A hA).symm)

private theorem fresh_lag_meas (C : Data d) (x : X) (i : Root C.p)
    (a : Prefix C.p C.H) (y : Y C) :
    Measurable (fun z : B=>ENNReal.ofReal
      (∑k,(gaussianE C (clock C) i a false .lag
        (center C.frame x i.val (List.ofFn a.2) y) z.1 z.2 k)^2)) := by
  let j := nodeSlot C i a
  let l := List.ofFn a.2
  let r := radius C.q i.val l
  let s : ℝ := 1/32
  let e₀ := full β (localRetained (ζ C) j s 0)
  let u := clock C
  let B₀ := nativeBare C u i a false .lag x
  let N₀ := localN C u x i a false .lag
  let R := fun z : B=>double j z.1 z.2 y
  have hR : Measurable R := by
    unfold R double VisitCoefficientFreshRefresh.refresh VisitRankOneGaussian.replaceProjection
    fun_prop
  have hT := (VisitCoefficientNativeChartData.native C x r i.val l j (slot_at C i a)
    (ζ C) β s 0).1
  have hs : s∈Ioc (0:ℝ) (1/16) := by norm_num [s]
  have hB := (VisitCoefficientLocalNativePrice.priced C (t:=0) (by norm_num) u (γ) x i a (ζ C)
    ⟨0,by simp⟩ hs (p:=10) le_rfl false .lag).1
  have hN (k) : ContDiff ℝ 2 (N₀ k) :=
    (VisitCoefficientNativeTwoFields.rowMap (VisitCoefficientBlockExtraction.localP (d:=d) j) k).contDiff.comp
      ((VisitCoefficientLocalNativePrice.regular C u i a false .lag).comp (hT.of_le (by simp)))
  have hG : Measurable (fun z : Y C=>ENNReal.ofReal
      (∑k,(residual (γ) β e₀ (B₀ k) (N₀ k) z)^2)) :=
    (Finset.measurable_sum _ (fun k _=>
      ((VisitCoefficientResidualMotion.smooth (γ) gain_spec.2.2 e₀
        (B₀ k) (hB k) (N₀ k) (hN k)).continuous.pow 2).measurable)).ennreal_ofReal
  convert hG.comp hR using 1
  funext z
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  exact congrArg (fun t : ℝ=>t^2) (refreshed C (γ) x u i a false .lag (ζ C)
    (s:=s) (p:=10) le_rfl k z.1 z.2 y).symm

set_option maxHeartbeats 650000 in
private theorem static_payment (C : Data d) (i : Root C.p) (a : Prefix C.p C.H)
    (hFibre : ∀c : X,(∫⁻ w,∫⁻ g,ENNReal.ofReal
      (∑k,(gaussianE C (clock C) i a false .lag c w g k)^2) ∂γ ∂γ) ≤
        ENNReal.ofReal ((ε C.A C.k)^5)) :
    (∫z,logAt C i a 1 z ∂((γ).prod (stdGaussian (Y C)))) ≤ (ε C.A C.k)^5 := by
  let ρ := stdGaussian (Y C)
  let Q := reference X
  let : IsProbabilityMeasure Q := inferInstanceAs (IsProbabilityMeasure ((γ).prod γ))
  let K := (ε C.A C.k)^5
  have hK : 0≤K := pow_nonneg (Precision.ε₀_pos (by have := C.k16;omega)).le _
  let R := fun z : Y C×B=>double (nodeSlot C i a) z.2.1 z.2.2 z.1
  have hR : MeasurePreserving R (ρ.prod Q) ρ := fresh C i a
  let f := logAt C i a 1
  have hf : Integrable f ((γ).prod ρ) := log_integrable C i a
  have hbound : ∀ᵐ x ∂γ,(∫ y,f (x,y) ∂ρ) ≤ K := by
    filter_upwards [hf.prod_right_ae] with x hx
    let fx := fun y=>f (x,y)
    let g := fx ∘ R
    have hg : Integrable g (ρ.prod Q) := hR.integrable_comp_of_integrable hx
    have hE : (∫ y,fx y ∂ρ) = ∫ v,g v ∂(ρ.prod Q) := by
      have h := integral_map hR.measurable.aemeasurable
        (show AEStronglyMeasurable fx (Measure.map R (ρ.prod Q)) from hR.map_eq.symm ▸ hx.aestronglyMeasurable)
      rw [hR.map_eq] at h
      exact h
    have hEach (y : Y C) : (∫ z,g (y,z) ∂Q) ≤ K := by
      let l := List.ofFn a.2
      let r := radius C.q i.val l
      let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val l
      let c := center C.frame x i.val l y
      let Θ := fun z : B=>phi0 C.frame hr.1 hr.2 1 (c,z)
      have hAA : 90≤C.A := by have := C.hA;omega
      have hh := scheduled hAA C.k16 rfl C.cut C.hk hr.1 hr.2 C.hU C.hsc C.hlip C.x₀ C.hmode
      have hF (t : ℝ) (ht : 0<t) (_ht' : t≤1) : ContDiff ℝ 3 (C.frame.force t) :=
        force_smooth C t ht 3
      have hPay : (∫⁻ z,ENNReal.ofReal
          (‖r⁻¹ • (hhatCLM Θ 0 z).comp (prodContinuousLinearEquiv 2 ℝ X X).toContinuousLinearMap‖^2) ∂Q)
          ≤ ENNReal.ofReal K := by
        apply le_trans (lintegral_mono (fun z=>seed_mark C x i a y z))
        let G := fun z : B=>ENNReal.ofReal
          (∑k,(gaussianE C (clock C) i a false .lag c z.1 z.2 k)^2)
        have hMeas : Measurable G := fresh_lag_meas C x i a y
        change (∫⁻ z,G z ∂((γ).prod γ)) ≤ _
        rw [lintegral_prod G hMeas.aemeasurable]
        exact hFibre c
      have hEqu (z : B) : g (y,z) = VisitImpulsePhysicalFibreDefect.defect C.frame hr.1 hr.2 1 (c,z) := by
        obtain ⟨hCenter,hW,hG⟩ := VisitCoefficientZeroLaw.values C x i a z.1 z.2 y
        change center C.frame x i.val l (R (y,z))=c at hCenter
        change readBlock (noise (nodeSlot C i a)).castSucc (R (y,z))=z.1 at hW
        change readBlock (active (nodeSlot C i a)).castSucc (R (y,z))=z.2 at hG
        change VisitImpulsePhysicalFibreDefect.defect C.frame hr.1 hr.2 1
            (center C.frame x i.val l (R (y,z)),
              (readBlock (noise (nodeSlot C i a)).castSucc (R (y,z)),
                readBlock (active (nodeSlot C i a)).castSucc (R (y,z)))) = _
        rw [hCenter,hW,hG]
      have hw := V0903SeedGaussianFibre.actual C.frame hr.1 hr.2 1
        (hh.2.2 1 (by norm_num)) hh.1 hF c hK hPay
      simpa only [hEqu] using (show (∫ z,VisitImpulsePhysicalFibreDefect.defect C.frame hr.1 hr.2 1 (c,z) ∂Q)≤K from hw.2)
    change (∫ y,fx y ∂ρ)≤K
    rw [hE,integral_prod g hg]
    exact (integral_mono hg.integral_prod_left (integrable_const K) hEach).trans_eq (by simp)
  change (∫z,f z ∂((γ).prod ρ))≤K
  rw [integral_prod f hf]
  exact (integral_mono_ae hf.integral_prod_left (integrable_const K) hbound).trans_eq (by simp)

set_option maxHeartbeats 650000 in
theorem actual : ∃Amin:ℕ,∀{d h:ℕ}(C:Data d), Amin≤C.A → h+1=C.H →
    ∀w : N C.p h,
      let μ := (stdGaussian (Space d)).prod (stdGaussian (ArraySpace (M C.p h) d))
      Integrable (rawDefect C.frame 0 0 1 w) μ ∧
        (∫ z,rawDefect C.frame 0 0 1 w z ∂μ) ≤ (ε C.A C.k)^5 := by
  obtain ⟨Amin,hOrig⟩ := VisitCoefficientActualLocalOrigin.fibre 5
  refine ⟨Amin,?_⟩
  intro d h C hA hH w μ
  let i : Root C.p := ⟨w.val.2.1,w.property.2⟩
  let a : Prefix C.p C.H := ⟨⟨w.val.1.val,by have := w.property.1;omega⟩,w.val.2.2⟩
  let T : Y C→ArraySpace (M C.p h) d :=
    keep (select (p:=C.p) (h:=h)) ∘ castArray (congrArg (fun j=>Total C.p j+1) hH.symm)
  let Γ := (stdGaussian (Space d)).prod (stdGaussian (Y C))
  let f := rawDefect C.frame 0 0 1 w
  let g := logAt C i a 1
  have hT : MeasurePreserving T (stdGaussian (Y C)) (stdGaussian (ArraySpace (M C.p h) d)) :=
    V0903SeedGaussianAggregation.gaussian_origin C hH
  have hM : MeasurePreserving (Prod.map id T) Γ μ := (MeasurePreserving.id _).prod hT
  have hf : Measurable f :=
    VisitImpulseNativeCompactDefectMeas.actual C.frame 0 0 1 w
      (fun t ht _=> force_smooth C t ht 1)
  have hfg : f ∘ Prod.map id T = g := by
    funext z
    change rawDefect C.frame 0 0 1 w (compactState z.1
      (castArray (congrArg (fun j=>Total C.p j+1) hH.symm) z.2)) = _
    exact V0903SeedGaussianAggregation.address C hH i a z.1 z.2
  have hg : Integrable g Γ := log_integrable C i a
  have hI := hM.integrable_comp hf.aestronglyMeasurable
  rw [hfg] at hI
  refine ⟨hI.mp hg,?_⟩
  have hEq := integral_map hM.measurable.aemeasurable
    (show AEStronglyMeasurable f (Measure.map (Prod.map id T) Γ) from hf.aestronglyMeasurable)
  change (∫ z,f z ∂Measure.map (Prod.map id T) Γ) = ∫ z,(f ∘ Prod.map id T) z ∂Γ at hEq
  rw [hM.map_eq,hfg] at hEq
  change (∫ z,f z ∂μ) ≤ _
  rw [hEq]
  apply static_payment C i a
  intro c
  have hh := hOrig C hA (clock C) i a false .lag c
  rwa [←show ε C.A C.k=(base C)⁻¹ from Precision.ε₀_dyadic C.k16 rfl] at hh

end
end ColdStartV13.V0903SeedLocalGaussianRow

#assert_standard_axioms ColdStartV13.V0903SeedLocalGaussianRow.actual
#print axioms ColdStartV13.V0903SeedLocalGaussianRow.actual
