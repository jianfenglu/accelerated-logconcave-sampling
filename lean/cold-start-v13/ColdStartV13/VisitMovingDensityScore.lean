import ColdStartV13.VisitMovingInverseThirdJet
import ColdStartV13.VisitFullArrayThirdChart
namespace ColdStartV13.VisitMovingDensityScore
open Set Filter MeasureTheory
open scoped Topology
open ColdStartV13.VisitMovingInverse ColdStartV13.VisitFullArrayChart ColdStartV13.RelativeDeBruijn
noncomputable section
variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [CompleteSpace S] [FiniteDimensional ℝ S]
  [MeasurableSpace S] [BorelSpace S]

/-- Along the locally smooth true coordinate motion, the inverse Jacobian and
hence the native absolute score are differentiated in both coordinates.
Only fibre regularity is requested of the inverse, not parameter regularity. -/
theorem moving_density_score (μ : Measure S) [μ.IsAddHaarMeasure]
    (F : ℝ×S→S) (hF : ContDiff ℝ 3 F) (e : ℝ → S ≃ S) (D : Set ℝ) (hD : IsOpen D)
    (he : ∀ t∈D, ∀ z, e t z = F (t,z))
    (hf : ∀ t∈D, ContDiff ℝ 3 (e t)) (hi : ∀ t∈D, ContDiff ℝ 3 (e t).symm)
    (ρ : S→ℝ) (hρ : ContDiff ℝ 2 ρ) (hPos : ∀ z, 0<ρ z) :
    let g := fun y : ℝ×S => |(fderiv ℝ (e y.1).symm y.2).det| * ρ ((e y.1).symm y.2)
    let score := fun y : ℝ×S => fderiv ℝ (fun z => Real.log (g (y.1,z))) y.2
    (∀ t∈D, (densityLaw μ ρ).map (e t) = densityLaw μ (fun y => g (t,y))) ∧
    (∀ t∈D, ∀ y, ContDiffAt ℝ 2 g (t,y) ∧ 0<g (t,y) ∧ ContDiffAt ℝ 1 score (t,y)) ∧
    (∀ t∈D, ∀ z, DifferentiableAt ℝ (fun s => score (s,F (s,z))) t) := by
  intro g score
  have hVol (t : ℝ) (ht : t∈D) := positive_C2_density_of_chart μ (e t) (hf t ht) (hi t ht) ρ hρ hPos
  have hReg (t : ℝ) (ht : t∈D) (y : S) :
      ContDiffAt ℝ 2 g (t,y) ∧ 0<g (t,y) ∧ ContDiffAt ℝ 1 score (t,y) := by
    let z := (e t).symm y
    have heq : F (t,z) = y := (he t ht z).symm.trans ((e t).apply_symm_apply y)
    obtain ⟨I,_,hEq,hI,_⟩ := moving_inverse_third_jet F hF t z (e t) (he t ht)
      ((hi t ht).differentiable (by norm_num) _)
    rw [heq] at hEq hI
    let Inv := fun w : ℝ×S => (e w.1).symm w.2
    have hInv : ContDiffAt ℝ 3 Inv (t,y) := by
      apply hI.congr_of_eventuallyEq
      filter_upwards [hEq, (continuous_fst.continuousAt (x:=(t,y))).preimage_mem_nhds (hD.mem_nhds ht)] with w hw hwt
      apply (e w.1).injective
      exact ((e w.1).apply_symm_apply w.2).trans ((he w.1 hwt (I w)).trans hw).symm
    let π : (ℝ×S)×S → ℝ×S := fun z => (z.1.1,z.2)
    have hπ : ContDiff ℝ 3 π := (contDiff_fst.comp contDiff_fst).prodMk contDiff_snd
    have hProd : ContDiffAt ℝ 3 (Function.uncurry (fun w : ℝ×S => fun v : S => (e w.1).symm v)) ((t,y),y) :=
      hInv.comp ((t,y),y) (g:=Inv) (f:=π) hπ.contDiffAt
    have hOp : ContDiffAt ℝ 2 (fun w : ℝ×S => fderiv ℝ (e w.1).symm w.2) (t,y) :=
      hProd.fderiv contDiffAt_snd (by norm_num)
    let J := fun w : ℝ×S => (fderiv ℝ (e w.1).symm w.2).det
    have hJ : ContDiffAt ℝ 2 J (t,y) := determinant_C2.contDiffAt.comp _ hOp
    have hP : 0<g (t,y) := (hVol t ht).2.2 y
    have hn : J (t,y) ≠ 0 := by
      intro h
      change 0 < |J (t,y)| * ρ (Inv (t,y)) at hP
      rw [h,abs_zero,zero_mul] at hP
      exact lt_irrefl _ hP
    have hAbs : ContDiffAt ℝ 2 (fun w => |J w|) (t,y) := by
      rcases lt_or_gt_of_ne hn with h | h
      · apply hJ.neg.congr_of_eventuallyEq
        filter_upwards [hJ.continuousAt (Iio_mem_nhds h)] with w hw
        exact abs_of_neg hw
      · apply hJ.congr_of_eventuallyEq
        filter_upwards [hJ.continuousAt (Ioi_mem_nhds h)] with w hw
        exact abs_of_pos hw
    have hG : ContDiffAt ℝ 2 g (t,y) :=
      hAbs.mul (hρ.contDiffAt.comp _ (hInv.of_le (by norm_num)))
    have hLog := hG.log hP.ne'
    have hOpLog : ContDiffAt ℝ 2 (Function.uncurry
        (fun w : ℝ×S => fun v : S => Real.log (g (w.1,v)))) ((t,y),y) :=
      hLog.comp ((t,y),y) (f:=π) (hπ.of_le (by norm_num)).contDiffAt
    exact ⟨hG,hP,hOpLog.fderiv contDiffAt_snd (by norm_num)⟩
  refine ⟨fun t ht => (hVol t ht).1,hReg,?_⟩
  intro t ht z
  have h : ContDiffAt ℝ 1 (fun s => (s,F (s,z))) t :=
    contDiffAt_id.prodMk (((hF.of_le (by norm_num : (1:WithTop ℕ∞)≤3)).comp
      (contDiff_id.prodMk contDiff_const)).contDiffAt)
  exact (((hReg t ht (F (t,z))).2.2).comp t h).differentiableAt one_ne_zero
end
end ColdStartV13.VisitMovingDensityScore
#print axioms ColdStartV13.VisitMovingDensityScore.moving_density_score

