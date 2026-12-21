import ColdStartV13.V0808GainStarUpperPair
import ColdStartV13.V0808GainStarNativeB2
import ColdStartV13.V0808GainB2SelectedOmega
import ColdStartV13.VisitTerminalNativeOrigin

/-! Finiteness at every admitted precision of the exact B2 on the
original star observation, not just almost everywhere under a window. -/
namespace ColdStartV13.V0808GainStarB2Finite
open Set Filter MeasureTheory ProbabilityTheory InformationTheory
open VisitArrayConditioning VisitNativeAncestralDensity
open ClockScheduledHstarPrice (Data)
open ClockScheduledRetainedColumn (Reduction Total)
open VisitStackAuxiliaryFullLabels (M size)
open VisitActualTraceSlots (physicalCount)
open VisitNativeTraceRead (atom)
open VisitStackAuxiliaryBPDeckFits (oneClock)
open VisitStackAuxiliaryFixedLengthColumn (column)
open VisitStackAuxiliaryFixedLengthObservedLaw (observed take wide_integral)
open VisitStackAuxiliaryFixedLengthHstarPayoff (readMark markRow)
open VisitCoefficientWeightedTable (weighted weighted_mono)
open VisitCoefficientSplitArray (keep)
open VisitActualPathHessianPrice (pathRead path_potential_regular)
open V0808GainEndpointStarMaterial (StarMaterial)
open V0808GainUniformPhysicalTangent (uniform test test_mass)
open V0808GainNativeWindowB2Charge (window)
open V0808GainB2IntegratedGeometry (spare cost)
open V0808GainB2WholeTable.Radius (physicalRadius bounds)
open VisitPhysicalDiagonalMark (scale)
open VisitActualMatrixAdjoint (std)
open VisitActualNativeMomentumEnergy (observedMark rawRead rawRead_meas)
open VisitActualPhaseMomentumL2 (score continuous_score phase_energy)
open VisitObservedPhaseWhite (momentumObservedLaw)
open VisitSparePhysical (precisionGain)
open VisitJointPhaseWhite (Joint)
open RelativeDeBruijn (densityLaw)
open scoped ENNReal ContDiff BigOperators
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d
local notation "S" C:max => State d (M (Data.p C) h)
local notation "Y" C:max => ArraySpace (Total (Data.p C) (Data.H C)+1) d

private theorem one_row (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (u : C.ClockChoice) (μ : Measure X) (x : X) (ζ : Reduction C.p C.H)
    (s p : ℝ) (j : C.Idx) (y : Y C) :
    markRow C t u μ x ζ s p j y ≤
      ENNReal.ofReal C.a*ENNReal.ofReal (‖readMark C μ ζ s p y‖^2) := by
  rw [←ENNReal.ofReal_mul C.pars.1.le]
  apply ENNReal.ofReal_le_ofReal
  let w := (C.w t u j).d
  let v := readMark C μ ζ s p y
  exact ((path_potential_regular C.hk C.pars.1 (C.gain ht u j) C.hU C.hsc C.hlip C.x₀ C.hmode).2.1
    (pathRead x w (C.obs t u j x) (keep y)) v).2

theorem actual (C : Data d) (H : C.H=h+1) (E : S C≃S C)
    (c : Fin (M C.p h)→ℝ) (hStar : StarMaterial C H E c)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ν : Measure X) [IsProbabilityMeasure ν]
    (hKL : klDiv Λ (ν.prod (stdGaussian X))≠⊤)
    (ζ : Reduction C.p C.H) (θ : Icc (0:ℝ) 1)
    (k : ℝ→Joint X→ℝ) {s p : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p)
    (hk : ContDiff ℝ 2 (k p) ∧ (∀z,0<k p z) ∧
      (momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))).map
        (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) (k p)) :
    (∫⁻ y,window C H E ζ θ k 1 s p y ∂observed Λ (uniform ζ θ) s p H E)≠⊤ := by
  obtain ⟨_,_,hE,hI,hPos,_,_⟩ := V0808GainStarNativeB2.material C H E c hStar
  have hMove : ∀(y : S C) (v : X),E (y+atom (Fin.last (physicalCount C.p h+size C.p h)) v)=
      E y+atom (Fin.last (physicalCount C.p h+size C.p h)) v := by
    obtain ⟨E₀,rfl,hc,hF,hInv,hRows⟩ := hStar
    exact (VisitTerminalFullArrayPack.actual E₀ hF hInv).2.2.2.2
  let ζθ := uniform ζ θ
  let b := column (H ▸ ζθ : Reduction C.p (h+1)) s p
  let v := test (H ▸ ζ : Reduction C.p (h+1)) s
  let t : ℝ := 1/2
  let u := oneClock C
  let P := ENNReal.ofReal (C.q⁻¹^100*C.a)
  let W := window C H E ζ θ k 1 s p
  let Z := fun y : S C=>ENNReal.ofReal (‖observedMark (k p) p b E y‖^2)
  let Q := weighted t (fun _ : C.Idx=>ENNReal.ofReal C.a)
  have hQ : Q≠⊤ := by
    classical
    unfold Q weighted
    refine ENNReal.add_ne_top.mpr
      ⟨ENNReal.sum_ne_top.mpr (fun _ _=>ENNReal.ofReal_ne_top),
       ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top⟩
  have hPQ : P*Q≠⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hQ
  have hv : ∑i,(v i)^2≤4 :=
    (test_mass C.p1 (H ▸ ζ : Reduction C.p (h+1)) s).trans
      ((pow_le_pow_left₀ hs.1 hs.2 2).trans (by norm_num))
  have ht : t∈Icc 0 (1/2) := by norm_num [t]
  obtain ⟨hMW, hW⟩ := V0808GainB2SelectedOmega.exact_sample (std (I:=Fin d))
    C H E hE hI hPos (V0808GainStarNativeB2.certificate C H E c hStar)
    ht (by norm_num : (1:ℝ)^2≤1) u Λ ζθ hs hp (k p) hk.1 hk.2.1 hk.2.2 v hv
  let sr : Fin (M C.p h)→ℝ := physicalRadius C.q
  let R : ArraySpace (M C.p h) d→L[ℝ]ArraySpace (M C.p h) d :=
    (scale (d:=d) sr (fun i=>(bounds C.frame i).1.ne')).toContinuousLinearMap
  let W₀ : S C→ℝ≥0∞ := cost (std (I:=Fin d)) E R v b (k p) 1 (spare C ζθ s p) p
  have hW' : W=W₀ :=
    funext (V0808GainNativeWindowB2Charge.window_eq C H E hE hI hMove ζ θ k 1 s p)
  have mW₀ : Measurable W₀ := hMW
  have mW : Measurable W := hW'.symm ▸ mW₀
  let T := fun y=>rawRead b (E.symm y)
  let F := fun x : X×X=>ENNReal.ofReal (‖score (k p) p x‖^2)
  have hT : Measurable T := (rawRead_meas b).comp hI.continuous.measurable
  have hF : Measurable F := ((continuous_score (k p) hk.1 hk.2.1 p).norm.pow 2).measurable.ennreal_ofReal
  have hZF : Z=F∘T := by
    funext y
    change ENNReal.ofReal (‖(InnerProductSpace.toDual ℝ X).symm (score (k p) p (T y))‖^2)=_
    (rw [LinearIsometryEquiv.norm_map]; rfl)
  have mZ : Measurable Z := by rw [hZF]; exact hF.comp hT
  have hZpaid : (∫⁻ y,Z y ∂observed Λ ζθ s p H E) ≤
      ENNReal.ofReal (3*p)*Data.excess Λ ν := by
    have hMap : (observed Λ ζθ s p H E).map T=
        momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2)) :=
      V0808GainRawHighPosition.original_map C H Λ ζθ hs hp E hE.continuous hI.continuous
    let Γ := observed Λ ζθ s p H E
    calc
      _=(∫⁻y,(F∘T) y ∂Γ) :=
        congrArg (fun g : S C→ℝ≥0∞=>∫⁻y,g y ∂Γ) hZF
      _=(∫⁻x,F x ∂Γ.map T) := (lintegral_map hF hT).symm
      _≤_ := by
        have hMap' : Γ.map T=momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2)) := hMap
        rw [hMap']
        exact phase_energy Λ ν hKL hp (k p) hk.1 hk.2.1 hk.2.2
  have hRead := VisitStackAuxiliaryFixedLengthNativeMark.at_keep Λ C.p1 ζθ H hs hp E
    (k p) hk.1 hk.2.1 hk.2.2
  have hCompare : (∫⁻ y,W y ∂observed Λ ζθ s p H E)≤
      ∫⁻ y,(P*Q)*Z y ∂observed Λ ζθ s p H E := by
    have mPZ : Measurable (fun y : S C=>(P*Q)*Z y) := measurable_const.mul mZ
    rw [wide_integral Λ ζθ s p H E hE.continuous.measurable W mW,
      wide_integral Λ ζθ s p H E hE.continuous.measurable (fun y : S C=>(P*Q)*Z y) mPZ]
    apply lintegral_mono_ae
    filter_upwards [hRead,hW] with x hx hWx
    apply lintegral_mono
    intro y
    have hPaid : W₀ (E (take H (x,y))) ≤
        P*weighted t (fun j=>markRow C t u (Λ.condKernel x) x ζθ s p j y) := hWx y
    rw [hW']
    refine hPaid.trans ?_
    have hZ : Z (E (take H (x,y)))=ENNReal.ofReal (‖readMark C (Λ.condKernel x) ζθ s p y‖^2) := by
      change ENNReal.ofReal (‖observedMark (k p) p b E (E (take H (x,y)))‖^2)=_
      rw [show observedMark (k p) p b E (E (take H (x,y)))=readMark C (Λ.condKernel x) ζθ s p y from hx y]
    change P*(weighted t (fun j=>markRow C t u (Λ.condKernel x) x ζθ s p j y))≤
      (P*Q)*Z (E (take H (x,y)))
    rw [mul_assoc P Q (Z (E (take H (x,y))))]
    refine mul_le_mul' le_rfl ?_
    calc
      _ ≤ weighted t (fun _ : C.Idx=>ENNReal.ofReal C.a*Z (E (take H (x,y)))) :=
        weighted_mono t (fun j : C.Idx=>markRow C t u (Λ.condKernel x) x ζθ s p j y)
          (fun _ : C.Idx=>ENNReal.ofReal C.a*Z (E (take H (x,y))))
          (fun j=>by rw [hZ]; exact one_row C ht u (Λ.condKernel x) x ζθ s p j y)
      _ = Q*Z (E (take H (x,y))) := by
        unfold Q weighted
        rw [add_mul,Finset.sum_mul,mul_assoc]
  rw [lintegral_const_mul' (P*Q) Z hPQ] at hCompare
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hPQ
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top))
    (hCompare.trans (mul_le_mul' le_rfl hZpaid))

end
end ColdStartV13.V0808GainStarB2Finite
#assert_standard_axioms ColdStartV13.V0808GainStarB2Finite.actual
