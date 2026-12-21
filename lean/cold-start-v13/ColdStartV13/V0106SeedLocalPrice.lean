import ColdStartV13.V0106LocalPrice
import ColdStartV13.VisitEdropStaticRateCore
import ColdStartV13.VisitEdropClockBillFinite
import ColdStartV13.VisitEdropInitialSignedSetup
import ColdStartV13.VisitImpulseLocalEntropyInputSelected
import ColdStartV13.VisitImpulseNativeHhatAllClocks
import ColdStartV13.V0106SeedEntropy
import ColdStartV13.VisitStackAuxiliaryRetainKeep

/-! The local score and lag estimates hold for an arbitrary finite-KL
physical entrance, not only for a post-noise history. In particular
they apply to the actual Gaussian initialization. -/
namespace ColdStartV13.V0106SeedLocalPrice
open MeasureTheory ProbabilityTheory InformationTheory Set ComparisonMomentStep
open VisitArrayConditioning ClockScheduledHstarPrice VisitImpulseClockEstimates
open VisitEdropInitialSignedSetup VisitEdropClockBillFinite VisitEdropInitialPaidSignedQ
open VisitImpulseNativeRootAvLog VisitGaussianSupply ScheduledComparisonLaw
open VisitImpulseNativeTypedCovector VisitCoefficientBracketLaw VisitCoefficientSourceBochner
open VisitCoefficientPhysicalPath VisitCoefficientActiveBudget VisitCoefficientJointHessianPrice
open VisitProjectionWeights VisitImpulseNativeNonzeroAdjoint VisitSparePhysical
open ClockScheduledRetainedColumn RetainedWarmLikelihood GibbsCurvature ExponentialSquareMoment
open VisitTerminalAllLabels VisitImpulseCompactObservedRaw VisitImpulseNativeCompactDefectRead
open VisitImpulseCompactClockReads VisitTerminalFullArrayPack VisitSubarrayCoordinates
open VisitImpulseTreeRestriction ClockScheduledTableAddresses VisitTerminalAllNodeTape
open VisitImpulseNativePhaseSource VisitImpulseNativeStaticPhaseLog VisitCoefficientRetainedRows
open VisitEdropStaticRateCompactor (addressEquiv LocalAddr)
open VisitLengthDensity (sample)
open private standard_ell_zero from ColdStartV13.VisitFullMomentumHeatScore
open scoped ENNReal ProbabilityTheory
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d
local notation "γ" => stdGaussian X

theorem general : ∃ Amin : ℕ,∀ {d : ℕ} (C : Data d), Amin≤C.A →
    ∀ (Λ : Measure (Space d×Space d)) [IsProbabilityMeasure Λ], HasMoment Λ →
    ∀ (ν : Measure (Space d)) [IsProbabilityMeasure ν], klDiv Λ (ν.prod (stdGaussian (Space d)))≠⊤ →
    ∀step,VisitEdropStaticRateCompactor.localTotal C step Λ ≤
      (clockPrice C*ENNReal.ofReal C.a*budget C step Λ ν 0).toReal := by
  obtain ⟨A₀,H₀⟩ := V0106LocalPrice.local_rate_le
  obtain ⟨A₁,H₁⟩ := VisitImpulseLocalEntropyInputSelected.manuscript
  obtain ⟨A₂,H₂⟩ := VisitImpulseNativeHhatAllClocks.actual
  refine ⟨max A₀ (max A₁ A₂),?_⟩
  intro d C hA Λ _ hMom ν _ hKL step
  let T := budget C step Λ ν 0
  let W := clockPrice C*ENNReal.ofReal C.a*T
  have hW : W≠⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top (price_finite C) ENNReal.ofReal_ne_top)
    (budget_finite C step Λ ν 0 (by simp) hKL)
  have ht : (0:ℝ)∈Icc 0 (1/2) := by norm_num
  have hS : localSigned C step Λ≤localScorePrice C*ENNReal.ofReal C.a*T :=
    H₁ C ((le_max_left _ _).trans ((le_max_right _ _).trans hA)) Λ ν hKL step 0 ht (physical C)
  have hL : localLag C step Λ≤localLagPrice C*ENNReal.ofReal C.a*T :=
    H₂ C ((le_max_right _ _).trans ((le_max_right _ _).trans hA)) step Λ ν hKL 0 ht (physical C)
  have hpay : localSigned C step Λ+localLag C step Λ≤W := (add_le_add hS hL).trans (by
    rw [←add_mul,←add_mul];apply mul_le_mul' _ le_rfl;apply mul_le_mul' _ le_rfl
    unfold clockPrice;rw [add_assoc];exact le_add_left le_rfl)
  have hfin := ENNReal.add_ne_top.mp (ne_top_of_le_ne_top hW hpay)
  have hR := ENNReal.toReal_mono hW hpay
  rw [ENNReal.toReal_add hfin.1 hfin.2] at hR
  exact (H₀ C ((le_max_left _ _).trans hA) Λ hMom ν hKL step hfin.2).trans hR

theorem seed_cond :
    ∀ᵐ x ∂((γ).prod γ).fst, ((γ).prod γ).condKernel x=γ := by
  let K := Kernel.const X γ
  have he : (γ).prod γ=((γ).prod γ).fst⊗ₘK := by rw [Measure.fst_prod,Measure.compProd_const]
  exact (eq_condKernel_of_measure_eq_compProd K he).mono (fun _ h=>h.symm)

theorem seed_array (C : Data d) (ζ : Reduction C.p C.H) {s r : ℝ}
    (hs : s∈Icc (0:ℝ) (1/16)) (hr : 10≤r) :
    VisitImpulseNativeTypedCovector.law C γ ζ s r=stdGaussian (Raw C) := by
  let β := VisitCoefficientJointHessianPrice.gain r
  let e := full β (retained C.p C.H ζ s)
  obtain ⟨hb,hb₂,hb₁⟩ := physical_gain hr
  have hh : 1/2≤β^2 := by rw [show β^2=_ from hb₂,le_div_iff₀ (by linarith : 0<1+r)];linarith
  have he : (∑ k,e k^2)=β^2 := (initial_path C.p1 ζ hs hh).1
  change (_root_.ColdStartV13.VisitRetainedArrayBayes.sourceRetainedJoint γ (axis β e) β).fst=_
  rw [retained_density γ hb₁ _ (axis_unit hb e he)]
  simp only [standard_ell_zero hb₁,Real.exp_zero,ENNReal.ofReal_one]
  exact withDensity_one

theorem phase_std (C : Data d) (ζ : Reduction C.p C.H) {s r : ℝ}
    (hs : s∈Icc (0:ℝ) (1/16)) (hr : 10≤r) :
    let β := VisitCoefficientJointHessianPrice.gain r
    let e := full β (retained C.p C.H ζ s)
    phase ((γ).prod γ) β e=(γ).prod (stdGaussian (Raw C)) := by
  intro β e
  let κ := kernel ((γ).prod γ).condKernel β e
  have he : κ=ᵐ[((γ).prod γ).fst] Kernel.const X (stdGaussian (Raw C)) := by
    filter_upwards [seed_cond (d:=d)] with x hx
    change kernel ((γ).prod γ).condKernel β e x=_
    rw [kernel_apply,hx,Kernel.const_apply]
    exact seed_array C ζ hs hr
  unfold phase
  rw [Measure.compProd_congr he,Measure.compProd_const,Measure.fst_prod]

theorem log_integrable (C : Data d) (i : Root C.p) (a : Prefix C.p C.H) :
    Integrable (logAt C i a 1) ((γ).prod (stdGaussian (Raw C))) := by
  let ζ := VisitImpulseClockEstimates.physical C
  let β := VisitCoefficientJointHessianPrice.gain 10
  let e := full β (retained C.p C.H ζ 0)
  have he := phase_std C ζ (s:=0) (r:=10) (by norm_num) le_rfl
  have h := (VisitImpulseNativeStaticPhaseLog.actual C ((γ).prod γ) (prod_hasMoment std_hasMoment std_hasMoment)
    β e i a (b:=1) (by norm_num)).1
  change phase ((γ).prod γ) β e=_ at he
  rwa [he] at h

private theorem cast_std {u v : ℕ} (e : u=v) :
    (stdGaussian (ArraySpace u d)).map (castArray (d:=d) e)=stdGaussian (ArraySpace v d) := by
  subst v;exact Measure.map_id

theorem raw_read (C : Data d) (hH : h+1=C.H) (g₁ g₂ : ℝ) (w : N C.p h) :
    let e := VisitEdropStaticRateCompactor.addressEquiv C hH w
    let A := ArraySpace (M C.p h) d
    let Φ := fun z : X×Raw C=>VisitImpulseNativeStaticPhaseLog.logAt C e.1 e.2 1 z
    Integrable (rawDefect C.frame g₁ g₂ 1 w) ((γ).prod (stdGaussian A)) ∧
    (∫z,rawDefect C.frame g₁ g₂ 1 w z ∂(γ).prod (stdGaussian A))=∫z,Φ z ∂(γ).prod (stdGaussian (Raw C)) := by
  intro e A Φ
  let k := select (p:=C.p) (h:=h)
  let ec := congrArg (fun i=>Total C.p i+1) hH.symm
  let B := ArraySpace (Total C.p (h+1)+1) d
  let M₀ : Raw C→A := (keep k) ∘ castArray ec
  have mC : Measurable (castArray (d:=d) ec) := VisitInitialEntropyRelabel.cast_measurable ec
  have mM : Measurable M₀ := (keep k).continuous.measurable.comp mC
  have hAL : (stdGaussian (Raw C)).map M₀=stdGaussian A := by
    rw [show M₀=(keep k) ∘ castArray ec from rfl,←Measure.map_map (keep k).continuous.measurable mC,
      cast_std,VisitStackAuxiliaryRetainKeep.keep_std]
  have hL : ((γ).prod (stdGaussian (Raw C))).map (Prod.map id M₀)=(γ).prod (stdGaussian A) := by
    rw [← Measure.map_prod_map _ _ measurable_id mM,Measure.map_id,hAL]
  have hA : 90≤C.A := by have := C.hA;omega
  have hF (u : ℝ) (hu : 0<u) (_ : u≤1) : ContDiff ℝ 1 (C.frame.force u) :=
    (VisitImpulseScheduledFibrePrice.scheduled (r:=1) hA C.k16 rfl C.cut C.hk one_pos le_rfl C.hU C.hsc C.hlip C.x₀ C.hmode).2.1 u hu
  have hf := VisitImpulseNativeCompactDefectMeas.actual C.frame g₁ g₂ 1 w hF
  have ef : rawDefect C.frame g₁ g₂ 1 w ∘ Prod.map id M₀=Φ := by
    funext z
    change rawDefect C.frame g₁ g₂ 1 w (compactState z.1 (castArray ec z.2))=_
    rw [VisitImpulseNativeCompactDefectRead.pointwise]
    exact VisitImpulseNativeStaticClockAddress.actual C hH e.1 e.2 1 z.1 z.2
  rw [←hL,integrable_map_measure hf.aestronglyMeasurable (measurable_id.prodMap mM).aemeasurable,
    integral_map (measurable_id.prodMap mM).aemeasurable hf.aestronglyMeasurable]
  refine ⟨ef.symm ▸ log_integrable C e.1 e.2,?_⟩
  exact congrArg (fun f=>∫z,f z ∂(γ).prod (stdGaussian (Raw C))) ef

theorem endpoint_seed (C : Data d) (step : ℕ) (i : Root C.p) (a : Prefix C.p C.H) (o : Realization d×ℝ) :
    VisitImpulseNativeLocalOuterEndpoint.endpoint C ((γ).prod γ) step i a (VisitImpulseClockEstimates.physical C) o =
    ∫z,logAt C i a 1 z ∂(γ).prod (stdGaussian (Raw C)) := by
  let ζ := VisitImpulseClockEstimates.physical C
  let s := sample step o.1
  let r := max 10 o.2
  have hs : s∈Icc (0:ℝ) (1/16) := VisitGaussianDirection.sampleLength_small _ _
  have he : ∀ᵐ x ∂((γ).prod γ).fst, VisitImpulseNativeTypedCovector.law C (((γ).prod γ).condKernel x) ζ s r=stdGaussian (Raw C) := by
    filter_upwards [seed_cond (d:=d)] with x hx
    rw [hx];exact seed_array C ζ hs (le_max_left _ _)
  have hfst : ((γ).prod γ).fst=γ := Measure.fst_prod
  unfold VisitImpulseNativeLocalOuterEndpoint.endpoint
  rw [integral_prod (logAt C i a 1) (log_integrable C i a)]
  calc
    _ = ∫ x,∫ y,logAt C i a 1 (x,y) ∂stdGaussian (Raw C) ∂((γ).prod γ).fst := by
      apply integral_congr_ae
      filter_upwards [he] with x hx
      change (∫y,logAt C i a 1 (x,y) ∂VisitImpulseNativeTypedCovector.law C (((γ).prod γ).condKernel x) ζ s r)=_
      rw [hx]
    _ = _ := congrArg (fun m : Measure X=> ∫ x,∫ y,logAt C i a 1 (x,y) ∂stdGaussian (Raw C) ∂m) hfst

/-- Exact sum identity for the physical zero stage. The two independent
Gaussians are the actual seed; no successor phase is substituted. -/
theorem seed_local (C : Data d) (hH : h+1=C.H) (g₁ g₂ : ℝ) (step : ℕ) :
    (∫z, ∑w : N C.p h,rawDefect C.frame g₁ g₂ 1 w z ∂(γ).prod (stdGaussian (ArraySpace (M C.p h) d)))=
      VisitEdropStaticRateCompactor.localTotal C step ((γ).prod γ) := by
  let A := ArraySpace (M C.p h) d
  let D := (γ).prod (stdGaussian A)
  let e := addressEquiv C hH
  let ζ := VisitImpulseClockEstimates.physical C
  let f := fun v : LocalAddr C=>∫z,logAt C v.1 v.2 1 z ∂(γ).prod (stdGaussian (Raw C))
  let G := baseMeasure d
  let π := OuterTableColumns.bracketMeasure (C.L:ℝ)
  let : IsProbabilityMeasure π := VisitMixedBracketTail.bracket_probability (by exact_mod_cast C.pars.2.2)
  rw [integral_finsetSum _ (fun v _=>(raw_read C hH g₁ g₂ v).1)]
  have hsum : (∑w : N C.p h, ∫z,rawDefect C.frame g₁ g₂ 1 w z ∂D)=∑a : LocalAddr C, f a := by
    calc
      _ = ∑w : N C.p h,f (e w) := Finset.sum_congr rfl (fun w _=>(raw_read C hH g₁ g₂ w).2)
      _ = _ := e.sum_comp f
  rw [hsum]
  unfold VisitEdropStaticRateCompactor.localTotal
  apply Finset.sum_congr rfl
  intro v _
  rw [←VisitEdropLocalEndpointMean.actual C ((γ).prod γ) (prod_hasMoment std_hasMoment std_hasMoment)]
  change f v=∫o,∫w,VisitImpulseNativeLocalOuterEndpoint.endpoint C ((γ).prod γ) step v.1 v.2 ζ (o,w) ∂π ∂G
  symm
  calc
    _ = ∫ o : Realization d,∫ _w : ℝ,f v ∂π ∂G := by
      apply integral_congr_ae (ae_of_all _ (fun o=>?_))
      apply integral_congr_ae (ae_of_all _ (fun w=>?_))
      exact endpoint_seed C step v.1 v.2 (o,w)
    _ = _ := by simp [G]

end
end ColdStartV13.V0106SeedLocalPrice
#assert_standard_axioms ColdStartV13.V0106SeedLocalPrice.general

#assert_standard_axioms ColdStartV13.V0106SeedLocalPrice.raw_read
#assert_standard_axioms ColdStartV13.V0106SeedLocalPrice.seed_local
#print axioms ColdStartV13.V0106SeedLocalPrice.general
#print axioms ColdStartV13.V0106SeedLocalPrice.raw_read
#print axioms ColdStartV13.V0106SeedLocalPrice.seed_local
