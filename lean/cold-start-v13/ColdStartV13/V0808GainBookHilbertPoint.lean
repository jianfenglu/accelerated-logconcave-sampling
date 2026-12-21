import ColdStartV13.StandardAxiomAudit
import ColdStartV13.VisitStackOriginalWeightedScore
import ColdStartV13.VisitStackScheduledReference
import ColdStartV13.VisitNativeTranslatedReference
import ColdStartV13.VisitActualAngularMixed
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-! The array component of the same-Book full Hilbert telescoping
price. The left side is the relative array score of the original
ambient fitted chart minus its literal preshear angular momentum
component. Inverse radii act on the physical array score exactly once;
the positive position-square term is discarded, never estimated by a
minimum physical radius. The remaining marked coordinates include
both root labels and all three labels of every chronological block. -/
namespace ColdStartV13.V0808GainBookHilbertPoint
open Set Finset MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitNativeTraceRead ColdStartV13.VisitTriangularTrace
open ColdStartV13.VisitStackProgramRoutes (pack)
open ColdStartV13.VisitStackScaledPath (Program center weightsOk)
open ColdStartV13.VisitStackScaleConjugacy (Radii scaled)
open ColdStartV13.VisitStackScaledReadRows (ReadIdx)
open ColdStartV13.VisitStackActualReferenceProduct (Book gammaTape obsRef origin)
open ColdStartV13.VisitStackBookLagAssembly (Marked)
open ColdStartV13.VisitStackFullSourceLaw (fitted rawLog observedLog scaledScore)
open ColdStartV13.VisitStackOriginalWeightedScore (difference dx dA squared)
open ColdStartV13.VisitStackFullLagPrice (undo)
open ColdStartV13.VisitStackNativeComplementFactor (actual_ref gaussianComplement)
open ColdStartV13.VisitStackConditionalReference (heat heat_pos)
open ColdStartV13.VisitStackScheduledReference (heat_eq)
open ColdStartV13.VisitNativeChronologicalBridge (packs_position assignedRadius assignedRadius_pos)
open ColdStartV13.VisitStackParallelDet (split)
open ColdStartV13.VisitTraceExtension (parallelChart_jets)
open ColdStartV13.VisitStackRawRefRegularity (inverse_regular)
open ColdStartV13.VisitPhysicalDiagonalMark (scale)
open ColdStartV13.VisitComplementDensity (stdDensity stdDensity_pos)
open ColdStartV13.VisitAmbientGainPDE (raw raw_jets input_spatial log_std_fderiv mid)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitNativeArrayBilinear (G array_covector)
open ColdStartV13.VisitActualAngularMixed (Z)
open ColdStartV13.VisitGainNativeSpare (momentum)
open scoped ENNReal BigOperators ContDiff RealInnerProductSpace
noncomputable section
variable {d m n : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace m d
local notation "S" => State d m
local notation "H" => WithLp 2 S
local notation "T" => Tape X n

private theorem origin_pack (x : X) (v : ColdStartV13.VisitStackProgramRoutes.Array X n) :
    origin (pack x v)=x := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih v.1

/-- The complete original Gaussian complement is present on both
sides of the thermal reference, including the spare. -/
theorem reference (ν : Measure X) [IsProbabilityMeasure ν]
    (P : Program X n) (ρ : ℝ) (r : Slots m n) (hr : r.rows.Nodup) (D : A→L[ℝ]X)
    (hCenter : ∀ y : S,center P (r.pack y)=y.1+D y.2) (y : S) :
    obsRef ν P ρ (r.pack y)*gaussianComplement r ((split r.pack r.fill (pack_fill r hr)) y).2 =
      ColdStartV13.VisitNativeTranslatedReference.ref ν (ρ^2) D y := by
  let J := split (r.pack (d:=d)) r.fill (pack_fill r hr)
  have h := actual_ref r hr ν y
  have hOrigin : origin (r.pack y)=y.1 :=
    (congrArg origin (packs_position r y)).trans (origin_pack _ _)
  change heat ν 1 y.1*stdDensity y.2 =
    (heat ν 1 (origin (r.pack y))*gammaTape (r.pack y))*gaussianComplement r (J y).2 at h
  rw [hOrigin,mul_assoc] at h
  have hγ := mul_left_cancel₀ (heat_pos ν (zero_lt_one : (0:ℝ)<1) y.1).ne' h
  change (heat ν ρ (center P (r.pack y))*gammaTape (r.pack y))*gaussianComplement r (J y).2 =
    ColdStartV13.HeatEquation.density ν (ρ^2) (y.1+D y.2)*stdDensity y.2
  rw [mul_assoc,←hγ,hCenter,heat_eq]

theorem raw_smooth (ν : Measure X) [IsProbabilityMeasure ν]
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀ z,0<k z) (b : Fin m→ℝ) :
    ContDiff ℝ 2 (rawLog ν (raw k b)) := by
  obtain ⟨hF,hP⟩ := raw_jets k hk hkP b
  have hQ : ContDiff ℝ 2 (fun x : X=>heat ν 1 x) := by
    simp_rw [heat_eq,one_pow]
    exact (ColdStartV13.HeatEquation.gaussian_density_contDiff_pos ν (zero_lt_one : (0:ℝ)<1)).1
  have hRef : ContDiff ℝ 2 (fun y : S=>heat ν 1 y.1*stdDensity y.2) :=
    (hQ.comp contDiff_fst).mul (ColdStartV13.VisitComplementDensity.stdDensity_contDiff.comp contDiff_snd)
  exact (hF.log (fun y=>(hP y).ne')).sub
    (hRef.log (fun y=>(mul_pos (heat_pos ν (by norm_num) y.1) (stdDensity_pos y.2)).ne'))

/-- The full raw array log derivative is exactly lift(b) of the
original momentum score. The variance-one position reference
contributes nothing to a fixed-position array derivative. -/
theorem raw_array (ν : Measure X) [IsProbabilityMeasure ν]
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀ z,0<k z) (b : Fin m→ℝ)
    (y : S) : G (rawLog ν (raw k b)) y=lift b (momentum k b y) := by
  apply ext_inner_right ℝ
  intro v
  let M := fun a : X=>mid k (y.1,a)
  let D := (lift (d:=d) b).adjoint
  have hMJ : ContDiff ℝ 2 M := by
    let F := (WithLp.prodContinuousLinearEquiv 2 ℝ X X).symm
    have h : ContDiff ℝ 2 (mid k) := (hk.log (fun w=>(hkP w).ne')).comp F.contDiff
    let slice : X→X×X := fun a=>(y.1,a)
    have hSlice : ContDiff ℝ 2 slice := contDiff_const.prodMk contDiff_id
    exact h.comp hSlice
  have hM : Differentiable ℝ M := hMJ.differentiable (by norm_num)
  have hChain : fderiv ℝ (fun a : A=>M (D a)) y.2 v =
      fderiv ℝ M (D y.2) (D v) := by
    have h : fderiv ℝ (M ∘ ⇑D) y.2=(fderiv ℝ M (D y.2)).comp D :=
      ((hM (D y.2)).hasFDerivAt.comp y.2 D.hasFDerivAt).fderiv
    exact DFunLike.congr_fun h v
  have hLogJ : ContDiff ℝ 2 (Real.log ∘ raw k b) :=
    (raw_jets k hk hkP b).1.log (fun z=>((raw_jets k hk hkP b).2 z).ne')
  have hLog : Differentiable ℝ (Real.log ∘ raw k b) := hLogJ.differentiable (by norm_num)
  have hR : Differentiable ℝ (rawLog ν (raw k b)) :=
    (raw_smooth ν k hk hkP b).differentiable (by norm_num)
  let f := fun a : A=>rawLog ν (raw k b) (y.1,a)
  let g := fun a : A=>Real.log (raw k b (y.1,a))
  let j := fun a : A=>Real.log (stdDensity a)
  let C := Real.log (heat ν 1 y.1)
  let I := ContinuousLinearMap.inr ℝ X A
  let V := fun a : A=>(y.1,a)
  have hv : HasFDerivAt V I y.2 := hasFDerivAt_prodMk_right y.1 y.2
  have hFg : f=fun a=>g a-C-j a := by
    funext a
    change Real.log (raw k b (y.1,a))-Real.log (heat ν 1 y.1*stdDensity a)=_
    rw [Real.log_mul (heat_pos ν (by norm_num) y.1).ne' (stdDensity_pos a).ne']
    dsimp only [g,C,j]
    ring
  have hgd : DifferentiableAt ℝ g y.2 := by
    change DifferentiableAt ℝ ((Real.log ∘ raw k b) ∘ V) y.2
    exact ((hLog (V y.2)).hasFDerivAt.comp y.2 hv).differentiableAt
  have hjd : DifferentiableAt ℝ j y.2 := by
    have hj : ContDiff ℝ 2 j :=
      ColdStartV13.VisitComplementDensity.stdDensity_contDiff.log
        (fun a : A=>(stdDensity_pos a).ne')
    exact (hj.differentiable (by norm_num)) y.2
  have hy : V y.2=y := by cases y; rfl
  have hf₀ : fderiv ℝ f y.2=(fderiv ℝ (rawLog ν (raw k b)) y).comp I := by
    change fderiv ℝ (rawLog ν (raw k b) ∘ V) y.2=_
    have h := ((hR (V y.2)).hasFDerivAt.comp y.2 hv).fderiv
    rwa [hy] at h
  have hg₀ : fderiv ℝ g y.2=(fderiv ℝ (Real.log ∘ raw k b) y).comp I := by
    change fderiv ℝ ((Real.log ∘ raw k b) ∘ V) y.2=_
    have h := ((hLog (V y.2)).hasFDerivAt.comp y.2 hv).fderiv
    rwa [hy] at h
  have hf₁ : fderiv ℝ f y.2=fderiv ℝ g y.2-fderiv ℝ j y.2 := by
    rw [hFg]
    change fderiv ℝ ((fun a => g a - C) - j) y.2=_
    rw [fderiv_sub (hgd.sub_const C) hjd,fderiv_sub_const]
  have hf : fderiv ℝ f y.2 v=fderiv ℝ (rawLog ν (raw k b)) y (0,v) :=
    DFunLike.congr_fun hf₀ v
  have hg : fderiv ℝ g y.2 v=fderiv ℝ (Real.log ∘ raw k b) y (0,v) :=
    DFunLike.congr_fun hg₀ v
  have hSplit := DFunLike.congr_fun hf₁ v
  change fderiv ℝ f y.2 v=fderiv ℝ g y.2 v-fderiv ℝ j y.2 v at hSplit
  have hGaussian : fderiv ℝ j y.2 v = -⟪y.2,v⟫_ℝ := log_std_fderiv y.2 v
  have hSpatial : fderiv ℝ (Real.log ∘ raw k b) y (0,v)=
      fderiv ℝ (fun a : A=>M (D a)) y.2 v-⟪y.2,v⟫_ℝ := input_spatial k hk hkP b y.1 y.2 v
  have hDual : ⟪momentum k b y,D v⟫_ℝ=fderiv ℝ M (D y.2) (D v) := by
    change ⟪(toDual ℝ X).symm (fderiv ℝ M (D y.2)),D v⟫_ℝ=_
    exact toDual_symm_apply
  calc
    _ = fderiv ℝ (rawLog ν (raw k b)) y (0,v) := array_covector _ _ _
    _ = fderiv ℝ (fun a : A=>M (D a)) y.2 v := by
      rw [←hf,hSplit,hg,hSpatial,hGaussian,sub_neg_eq_add,sub_add_cancel]
    _ = ⟪momentum k b y,D v⟫_ℝ := hChain.trans hDual.symm
    _ = _ := (lift (d:=d) b).adjoint_inner_right (momentum k b y) v

/-- The original full-Hilbert row price, on the existing Book and
chart. This pointwise bound may be integrated on the exact scheduled
observation without a separate integrability hypothesis. -/
theorem actual {ν : Measure X} [IsProbabilityMeasure ν] {R : Radii n}
    {P : Program X n} {ρ : ℝ} {e : T≃T} {j : Fin (n+1)→T→ℝ}
    (B : Book ν R P ρ e j) (hρ : 0<ρ) (hP : weightsOk (scaled R P))
    (he : ContDiff ℝ 3 e) (r : Slots m n) (hr : r.rows.Nodup) (D : A→L[ℝ]X)
    (hCenter : ∀ y : S,center P (r.pack y)=y.1+D y.2)
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀ z,0<k z) (b : Fin m→ℝ) :
    let E := fitted r hr e
    let L := fun y : S=>Real.log (ColdStartV13.VisitChartContinuity.obs E (raw k b) y/
      ColdStartV13.VisitNativeTranslatedReference.ref ν (ρ^2) D y)
    let a := assignedRadius r R
    let K := scale (d:=d) a (fun i=>(assignedRadius_pos r R i).ne')
    let h := fun y=>G L y-lift b (Z k b E y)
    ∃ M : S→ReadIdx n→X, Continuous M ∧
      (∀ y,Marked ν R P e j (r.pack y)
        ((fderiv ℝ (rawLog ν (raw k b)) (E.symm y)).comp r.fill) (M y)) ∧
      ∀ y,ENNReal.ofReal (‖K.symm (h y)‖^2) ≤
        ENNReal.ofReal ((3*(n:ℝ)+2)*(2*(2+2*(n:ℝ)))^2)*∑ i,ENNReal.ofReal (‖M y i‖^2) := by
  intro E L a K h
  let f := raw k b
  have hF := raw_jets k hk hkP b
  have hRaw := raw_smooth ν k hk hkP b
  let A₀ := undo (d:=d) r R
  obtain ⟨M,hM,hMark,hPay⟩ := VisitStackFullLagPrice.actual B hρ hP r hr f hF.2 hRaw
  let N := M ∘ A₀.symm
  have hChart : ContDiff ℝ 3 E ∧ ContDiff ℝ 3 E.symm :=
    parallelChart_jets r.pack r.fill (pack_fill r hr) e he (inverse_regular B)
  have hObs (y : S) : 0 < ColdStartV13.VisitChartContinuity.obs E f y := by
    have hn := (VisitChartContinuity.det_inverse (C:=E.symm)
      (hChart.2.differentiable (by norm_num)) (hChart.1.differentiable (by norm_num)) y).1
    exact mul_pos (abs_pos.mpr hn) (hF.2 _)
  have hL : L=observedLog ν P ρ r hr e f := by
    funext y
    have hRef : 0<ColdStartV13.VisitNativeTranslatedReference.ref ν (ρ^2) D y := by
      change 0<ColdStartV13.HeatEquation.density ν (ρ^2) (y.1+D y.2)*stdDensity y.2
      rw [←heat_eq]
      exact mul_pos (heat_pos ν hρ _) (stdDensity_pos _)
    change Real.log (ColdStartV13.VisitChartContinuity.obs E f y/
      ColdStartV13.VisitNativeTranslatedReference.ref ν (ρ^2) D y)=_
    rw [Real.log_div (hObs y).ne' hRef.ne']
    unfold observedLog
    rw [reference ν P ρ r hr D hCenter y]
    rfl
  refine ⟨N,hM.comp A₀.symm.continuous,?_,fun y=>?_⟩
  · intro y
    have hy := hMark (A₀.symm y)
    change Marked ν R P e j (r.pack (A₀ (A₀.symm y)))
      ((fderiv ℝ (rawLog ν f) (E.symm (A₀ (A₀.symm y)))).comp r.fill) (N y) at hy
    rwa [A₀.apply_symm_apply] at hy
  · let w := A₀.symm y
    have hArr : h y=dA (difference ν P ρ r hr e f y) := by
      rw [show h y=G L y-lift b (Z k b E y) from rfl,hL]
      rw [show Z k b E y=momentum k b (E.symm y) from rfl,←raw_array ν k hk hkP b (E.symm y)]
      apply ext_inner_right ℝ
      intro v
      rw [inner_sub_left,array_covector,array_covector]
      unfold dA difference
      rw [toDual_symm_apply,ContinuousLinearMap.comp_apply,_root_.sub_apply]
      rfl
    have hh := squared B hρ r hr f hF.2 hRaw w
    change ‖scaledScore ν R P ρ r hr e f w‖^2 =
      ‖dx (difference ν P ρ r hr e f (A₀ w))‖^2+
      ‖K.symm (dA (difference ν P ρ r hr e f (A₀ w)))‖^2 at hh
    rw [show A₀ w=y from A₀.apply_symm_apply y,←hArr] at hh
    have hp := hPay (Measure.dirac w)
    change (∫⁻ u,ENNReal.ofReal (‖scaledScore ν R P ρ r hr e f u‖^2) ∂Measure.dirac w) ≤
      ENNReal.ofReal ((3*(n:ℝ)+2)*(2*(2+2*(n:ℝ)))^2)*
       ∑ i,∫⁻ u,ENNReal.ofReal (‖M u i‖^2) ∂Measure.dirac w at hp
    simp only [lintegral_dirac] at hp
    have hSq : ‖K.symm (h y)‖^2≤‖scaledScore ν R P ρ r hr e f w‖^2 := by
      rw [hh]
      exact le_add_of_nonneg_left (sq_nonneg _)
    exact (ENNReal.ofReal_le_ofReal hSq).trans hp

#assert_standard_axioms ColdStartV13.V0808GainBookHilbertPoint.reference
#assert_standard_axioms ColdStartV13.V0808GainBookHilbertPoint.raw_array
#assert_standard_axioms ColdStartV13.V0808GainBookHilbertPoint.actual
end
end ColdStartV13.V0808GainBookHilbertPoint
