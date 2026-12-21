import ColdStartV13.StandardAxiomAudit
import ColdStartV13.VisitStackAuxiliaryPaidNativePrices
import ColdStartV13.V0806SignedLocalObserved
import ColdStartV13.VisitCoefficientNativeOmegaTonelli
import ColdStartV13.VisitCoefficientLocalJointBorel

namespace ColdStartV13.V0806SignedLocalOmega
open Set MeasureTheory ProbabilityTheory InformationTheory ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGrid ColdStartV13.ComparisonTableTree
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.VisitCoefficientRetainedRows ColdStartV13.VisitCoefficientEarlierCenters
open ColdStartV13.VisitCoefficientFreshPhysicalCenter ColdStartV13.VisitCoefficientJointHessianPrice
open ColdStartV13.VisitStackAuxiliaryBareGridPoint ColdStartV13.VisitStackAuxiliaryBareGeometry
open ColdStartV13.VisitStackAuxiliaryPreadjoint ColdStartV13.VisitFreshActualPairChart
open ColdStartV13.VisitFreshLocalRows ColdStartV13.VisitFreshLiteralPair
open ColdStartV13.VisitCoefficientQuietDirections ColdStartV13.VisitCoefficientBlockExtraction
open ColdStartV13.VisitCoefficientNativeTwoFields ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.VisitStackAuxiliaryWeightedN ColdStartV13.VisitScheduledPhysicalScore
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.VisitCoefficientEarlierCenters
open ColdStartV13.ClockTableHessian ColdStartV13.ForceMixing ColdStartV13.GibbsCurvature
open ColdStartV13.GaussianObservationTwo ColdStartV13.VisitProjectionWeights
open ColdStartV13.VisitCoefficientNativeOmegaTonelli (clipLen swap survival_support)
open ColdStartV13.VisitCoefficientOmegaResidual (avg)
open ColdStartV13.VisitCoefficientOmegaPrice (bill)
open ColdStartV13.VisitStackAuxiliaryRefreshRow (zeroTime)
open ColdStartV13.VisitStackAuxiliaryTreeRestriction (select)
open ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw (observed)
open ColdStartV13.VisitStackAuxiliaryCoefficientNodeAddress (root branch)
open ColdStartV13.VisitTerminalAllNodeTape (N)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M)
open ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitObservedPhaseWhite ColdStartV13.RelativeDeBruijn
open ColdStartV13.VisitSparePhysical (precisionGain)
open ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitStackAuxiliaryBPNativeRawCovector (rel)
open ColdStartV13.VisitStackAuxiliaryFixedLengthColumn (column)
open ColdStartV13.VisitStackAuxiliaryTerminalCore (localCap)
open ColdStartV13.OuterTableColumns (bracketMeasure)
open ColdStartV13.ClockSurvivalTablePrice (survivalMeasure)
open scoped BigOperators ENNReal ContDiff
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d
local notation "B" => X×X
local notation "W" => V (Option Bool×Fin d)
local notation "A" C:max => ArraySpace (Total (Data.p C) (Data.H C)+1) d
local notation "S" C:max => State d (M (Data.p C) h)

/-- Joint Borel control for the signed grid/zero-gain local coefficient
at its original entering position, bracket and side coordinate. -/
theorem energy_meas (C : Data d) (i : Root C.p) (a : Prefix C.p C.H)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ζ : Reduction C.p C.H)
    (k : Option (Cube C.p)) (u : Times) (θ : X→B≃ᵐB) :
    let l := List.ofFn a.2
    let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val l
    (∀x z,θ x z=z+correction C.frame hr.1 hr.2 (pairTimes u k) x z) →
    Measurable (fun w : ℝ×(X×ℝ)=>VisitStackAuxiliaryGridOmega.energy C i a Λ ζ k u θ 1
      (clipLen w.1) w.2.1 (max 10 w.2.2)) := by
  intro l hr hθ
  let j := nodeSlot C i a
  let r := radius C.q i.val l
  let g₁ := pairG₁ C.q k
  let g₂ := pairG₂ C.q C.L k
  let tm := pairTimes u k
  let U := scaledPotential C.U C.a
  let μ := gibbs U
  let P := localP (d:=d) j
  let α := fun v : X×(A C)=>center C.frame v.1 i.val l v.2
  let b := fun v : X×(A C)=>(readBlock (noise j).castSucc v.2,readBlock (active j).castSucc v.2)
  let Θ := fun v : X×(A C)=>θ (α v) (b v)
  let m := fun v : X×(A C)=>α v+r • gainRead g₁ g₂ (Θ v)
  let q := meanForce μ U (r*noiseScale g₁ g₂) ∘ m
  let q₀ := meanForce μ U r ∘ α
  let src := fun (k : Option Bool×Fin d) (x : X)=>Bsrc C x r g₁ g₂ i.val l j θ k
  let F := physicalN none r (fittedRows C.frame hr.1 hr.2 0 (pairWeights C.p r C.q C.L tm))
  let mat := fun (k : Option Bool×Fin d) (x : X)=>Nrow (chart C.frame r x i.val l j) P F k
  have hA : 90≤C.A := by have := C.hA; omega
  have hα : Continuous α := VisitCoefficientLocalJointBorel.center_joint C i a
  have hb : Continuous b := ((readBlock (d:=d) (noise j).castSucc).continuous.comp continuous_snd).prodMk
    ((readBlock (d:=d) (active j).castSucc).continuous.comp continuous_snd)
  obtain ⟨θ',hθ',_,hΘ₀,_⟩ := actual_pair_chart hA C.k16 rfl C.cut C.hk hr.1 hr.2 C.hU C.hsc
    C.hlip C.x₀ C.hmode tm
  have he : θ'=θ := by
    funext x
    apply MeasurableEquiv.ext
    funext z
    exact (hθ' x z).trans (hθ x z).symm
  subst θ'
  have hΘ : Continuous Θ := hΘ₀.continuous.comp (hα.prodMk hb)
  have hm : Continuous m := hα.add (((gainRead g₁ g₂).continuous.comp hΘ).const_smul r)
  have hs : 0<noiseScale g₁ g₂ := by
    rw [noiseScale,gainNorm,Real.sq_sqrt (by positivity)]
    exact Real.sqrt_pos.mpr (sub_pos.mpr (pair_disk C k))
  have hq : Continuous q := (actual_physical_force_smooth C.hk C.pars.1 C.hU C.hsc C.hlip
    C.x₀ C.hmode (r*noiseScale g₁ g₂) (mul_pos hr.1 hs) 1).continuous.comp hm
  have hq₀ : Continuous q₀ := (actual_physical_force_smooth C.hk C.pars.1 C.hU C.hsc C.hlip
    C.x₀ C.hmode r hr.1 1).continuous.comp hα
  have hV : Continuous (fun v : X×(A C)=>(q v-q₀ v,r⁻¹ • (Θ v-b v)+along g₁ g₂ (q v))) :=
    (hq.sub hq₀).prodMk (((hΘ.sub hb).const_smul r⁻¹).add ((along g₁ g₂).continuous.comp hq))
  have hSrc (k : Option Bool×Fin d) : Measurable (Function.uncurry (src k)) := by
    rcases k with ⟨_|c,k⟩
    · exact ((PiLp.proj (𝕜:=ℝ) 2 (fun _ : Fin d=>ℝ) k).continuous.comp hV.fst).measurable
    · cases c
      · exact ((PiLp.proj (𝕜:=ℝ) 2 (fun _ : Fin d=>ℝ) k).continuous.comp hV.snd.fst).measurable
      · exact ((PiLp.proj (𝕜:=ℝ) 2 (fun _ : Fin d=>ℝ) k).continuous.comp hV.snd.snd).measurable
  have hT : Continuous (fun v : X×(A C)=>chart C.frame r v.1 i.val l j v.2) :=
    ((includeBlock none : X→L[ℝ]W).continuous.comp (hα.const_smul r⁻¹)).add
      (P.continuous.comp continuous_snd)
  obtain ⟨f,hf,hd,hiD⟩ := (physical_score hA C.k16 rfl C.cut C.hk hr.1 hr.2 C.hU C.hsc C.hlip
    C.x₀ C.hmode (0:X) tm (0:W)).1
  have hF : Continuous F := (VisitCoefficientScoreSmooth.physical none r _ f hf hd hiD).continuous
  have hMat (k) : Continuous (Function.uncurry (mat k)) := (rowMap P k).continuous.comp (hF.comp hT)
  have hOne (s : ℝ) : localRetained ζ j s 1=retained C.p C.H ζ s :=
    funext (fun j=>by simp only [localRetained,one_mul,ite_self])
  let F₀ (w : ℝ×(X×ℝ)) (v : Fin (Total C.p C.H)→ℝ) :=
    VisitCoefficientInitialEndpoint.energyAt (Λ.condKernel w.2.1) (gain (max 10 w.2.2))
      (full (gain (max 10 w.2.2)) v) (fun z=>src z w.2.1) (fun z=>mat z w.2.1)
  change Measurable (fun w : ℝ×(X×ℝ)=>F₀ w (localRetained ζ j (clipLen w.1) 1))
  have heq : (fun w : ℝ×(X×ℝ)=>F₀ w (localRetained ζ j (clipLen w.1) 1)) =
      (fun w=>F₀ w (retained C.p C.H ζ (clipLen w.1))) :=
    funext (fun w=>congrArg (F₀ w) (hOne (clipLen w.1)))
  rw [heq]
  exact VisitCoefficientNativeOmegaTonelli.energy_meas C Λ ζ src mat hSrc hMat

def slice (C : Data d) (H : C.H=h+1) (w : N C.p h) (Λ : Measure (X×X))
    [IsProbabilityMeasure Λ] (ζ : Reduction C.p C.H) (g₁ g₂ : ℝ) (k : Option (Cube C.p))
    (θ : X→B≃ᵐB) (E : S C≃S C) (J : X→ℝ) (f : ℝ→Joint X→ℝ) (s p : ℝ) :=
  let c := column (H ▸ ζ : Reduction C.p (h+1)) s p
  ∫⁻y,V0806SignedLocalObserved.cost C w g₁ g₂ (pairG₁ C.q k) (pairG₂ C.q C.L k)
    E θ (rel J (f p) c) y ∂observed Λ ζ s p H E

/-- Original compact, observed-chart lag cost, with the manuscript
order of integration (length, precision, observed state), and the same
finite-precision estimate even at the shifted upper endpoint. -/
theorem actual (target : ℕ) :
    ∃ Amin : ℕ,∀ {d h : ℕ} (C : Data d),Amin≤C.A→∀ (H : C.H=h+1) (w : N C.p h)
      (step : ℕ) {t : ℝ},t∈Icc (0:ℝ) (1/2)→∀ (_cl : C.ClockChoice)
      (Λ : Measure (Space d×Space d)) [IsProbabilityMeasure Λ] (ν : Measure (Space d))
      [IsProbabilityMeasure ν],klDiv Λ (ν.prod (stdGaussian (Space d)))≠⊤→
    ∀ (Ipos : ℝ≥0∞) (ζ : Reduction C.p C.H) (g₁ g₂ : ℝ) (k : Option (Cube C.p))
      (u : Icc (0:ℝ) 1) (θ : Space d→(Space d×Space d)≃ᵐ(Space d×Space d))
      (E : State d (M C.p h)≃State d (M C.p h)),Continuous E→Continuous E.symm→
    ∀ (J : Space d→ℝ),ContDiff ℝ 2 J→∀ (f : ℝ→Joint (Space d)→ℝ),
      (∀p,10≤p→ContDiff ℝ 2 (f p) ∧ (∀z,0<f p z) ∧
        (momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))).map
          (WithLp.toLp 2)=densityLaw (stdGaussian (Joint (Space d))) (f p))→
    let i := root C w
    let a := branch C H w
    let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val (List.ofFn a.2)
    (∀x v,θ x v=v+correction C.frame hr.1 hr.2 (pairTimes (zeroTime u) k) x v) →
    let m := slice C H w Λ ζ g₁ g₂ k θ E J f
    let K := ENNReal.ofReal (((2:ℝ)^C.L)⁻¹^target)
    (∫⁻s,∫⁻p,m s (max 10 p) ∂bracketMeasure C.L ∂survivalMeasure d step)≤
      2*K+(4*ENNReal.ofReal (VisitCoefficientLocalPolynomial.poly C*C.a))*bill C step Λ ν Ipos ∧
    ∀s∈Icc (0:ℝ) (1/16),∀p,10≤p→p≤VisitPrecisionAverage.endPoint C.L+6→
      m s p≤2*K+(4*localCap C .lag)*ENNReal.ofReal ((klDiv Λ (ν.prod (stdGaussian (Space d)))).toReal-
        (klDiv Λ.fst ν).toReal) := by
  obtain ⟨A₀,hA⟩ := VisitStackAuxiliaryPaidNativePrices.actual target
  refine ⟨A₀,?_⟩
  intro d h C hMin H w step t ht cl Λ iΛ ν iν hKL Ipos ζ g₁ g₂ k u θ E hE hI J hJ f hf i a hr hθ m K
  let en := VisitStackAuxiliaryGridOmega.energy C i a Λ ζ k (zeroTime u) θ 1
  have he {s p : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p) : m s p=∫⁻ x,en s x p ∂Λ.fst :=
    V0806SignedLocalObserved.at_precision C H w Λ ζ hs hp g₁ g₂ k (zeroTime u) θ E hE hI J hJ (f p)
      (hf p hp).1 (hf p hp).2.1 (hf p hp).2.2 hθ
  have hPay := hA C hMin step t ht cl Λ ν hKL Ipos ζ i a k u θ hθ
  constructor
  · refine le_trans ?_ hPay.1
    rw [swap C step Λ en (energy_meas C i a Λ ζ k (zeroTime u) θ hθ)]
    apply le_of_eq
    apply lintegral_congr_ae
    filter_upwards [survival_support d step] with s hs
    exact lintegral_congr (fun p=>he hs (le_max_left 10 p))
  · intro s hs p hp hEnd
    exact (he hs hp).trans_le (hPay.2 s hs p hp hEnd)

#print axioms energy_meas
#print axioms actual
end
end ColdStartV13.V0806SignedLocalOmega

#assert_standard_axioms ColdStartV13.V0806SignedLocalOmega.energy_meas
#assert_standard_axioms ColdStartV13.V0806SignedLocalOmega.actual
