import ColdStartV13.StandardAxiomAudit
import ColdStartV13.VisitStackOriginalFullW
import ColdStartV13.VisitStackActualWholePrices
import ColdStartV13.VisitStackHstarNumerics
import ColdStartV13.ClockScheduledHstarPrice
import ColdStartV13.VisitStackDiscreteCurvatureUnique

/-! Transfer a realized chronological program's full fixed-observation W/HS
estimate to its literal padded-array input. The complement costs nothing. -/
namespace ColdStartV13.V0806NativeStackTransfer
open Set MeasureTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitGrid ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableBounds
open ColdStartV13.VisitTriangularTrace ColdStartV13.VisitNativeTraceRead
open ColdStartV13.VisitStackScaledPath ColdStartV13.VisitStackProgramRegularity
open ColdStartV13.VisitStackScaleConjugacy ColdStartV13.VisitStackMixedScale
open ColdStartV13.VisitStackNativeLeaves ColdStartV13.VisitStackNativeFibreChart
open ColdStartV13.VisitStackArrayScale (unitRadii)
open ColdStartV13.VisitStackScheduleNativeProbe (rowPrice)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitStackProgramRoutes (Reads)
open ColdStartV13.VisitNativeChronologicalBridge
open ColdStartV13.VisitStackActualWholePrices (scheduled_fixed_price)
open ColdStartV13.VisitStackFullSourceLaw (fitted)
open ColdStartV13.VisitStackOriginalFullW (fitted_eq fixed restrict_norm_sq)
open ColdStartV13.VisitStackArrayRows (fromRows)
open ColdStartV13.VisitStackPhysicalJetField (nativeRead smooth_mono)
open ColdStartV13.VisitPositionFixedStackChart (input input_output)
open ColdStartV13.VisitStackPureGlobalFirst (native_first DiscreteH)
open ColdStartV13.VisitStackDiscreteCurvatureUnique (discreteH_unique)
open ColdStartV13.VisitStackAmbientCount (comparison_grid_count)
open ColdStartV13.VisitScheduledAccuracy (schedule_depth_le_inverse_q)
open ColdStartV13.VisitStackHstarNumerics (commonPrice)
open ColdStartV13.VisitPhysicalDiagonalMark (scale)
open ColdStartV13.VisitGramGeometry (hsSq)
open ColdStartV13.GibbsCurvature
open scoped NNReal ContDiff BigOperators
noncomputable section
variable {d m n : ℕ}
local notation "X" => Space d

set_option maxHeartbeats 950000 in
theorem actual (D : Data d) (hN : n≤D.k)
    (R : Radii n) (P : Program X n) (hReal : Realized D.frame D.p1 R P)
    (hFib : KnownFibres P) (hP : smooth 3 P) (hR : unitRadii R)
    (hW : weightsOk (scaled R P)) (hSmall : smallBlocks (rowPrice D.A D.k D.k16) (scaled R P))
    (hMix : mixedBlocks (rowPrice D.A D.k D.k16) R P)
    (r : Slots m n) (hr : r.rows.Nodup)
    (e : Tape X n≃Tape X n) (he : ∀z,e z=VisitStackScaledPath.chart P z)
    (heD : ContDiff ℝ 3 e) (heI : ContDiff ℝ 3 e.symm) :
    ∃ H : Reads X n→X→ℝ, DiscreteH D.frame (gibbs (scaledPotential D.U D.a)) R H ∧
      ∀ (x : X) (y : ArraySpace m d) (z : X) (b : Fin m→ℝ) {I : Type} [Fintype I]
        (basis : OrthonormalBasis I ℝ X),
        let raw := (x,y)
        let C := fitted r hr e
        let W := fun v : X => dArray C (C.symm (v,(C raw).2)) (lift b z)-lift b z
        let s := assignedRadius r R
        let hs := fun j=>(assignedRadius_pos r R j).ne'
        ‖dArray C raw (lift b z)-lift b z‖^2+hsSq basis (fderiv ℝ (fun v=>scale s hs (W v)) x)≤
          2*commonPrice D.q D.a*(∑j,(b j)^2)*H (nativeRead R P (x,selectArray r y)) z := by
  have hA : 90≤D.A := by have := D.hA; omega
  obtain ⟨c,H,hc,hObs,hcD,hcI,hDisc,hPrices⟩ :=
    scheduled_fixed_price hA D.k16 rfl D.cut hN D.hk D.hU D.hsc D.hlip D.x₀ D.hmode
      R P hP hReal hFib hR hW hSmall hMix
  let μ := gibbs (scaledPotential D.U D.a)
  obtain ⟨H',hDisc',hnn,_⟩ := native_first hA D.k16 rfl D.cut D.hk D.hU D.hsc D.hlip D.x₀ D.hmode
    R P (smooth_mono (by norm_num) P hP) hReal
  have hHpos : ∀ a z, 0≤H a z := (discreteH_unique D.frame μ hDisc' hDisc) ▸ hnn
  refine ⟨H,hDisc,?_⟩
  intro x y z b I iI basis raw C W s hs
  have hEq : C=fullFor r hr c := fitted_eq r hr P e c he hc hObs
  let a' := (C raw).2
  let v := fromRows (fun j=>b (label r j))
  have hSel := select_full r hr c raw
  rw [←hEq,select_pair,select_pair] at hSel
  have hPos : (C raw).1=x := (congrArg Prod.fst hSel).trans (hc _)
  have hPre : C.symm (x,a')=raw := by
    rw [show (x,a')=C raw from Prod.ext hPos.symm rfl,Equiv.symm_apply_apply]
  have hA' : selectArray r a'=(c (x,selectArray r raw.2)).2 := by
    have h := congrArg (fun v : X×VisitStackProgramRoutes.Array X n=>v.2) hSel
    exact h
  have hInp : input c x (selectArray r a')=selectArray r raw.2 := by
    rw [hA']
    exact input_output c hc x _
  let V := H (nativeRead R P (x,selectArray r raw.2)) z
  have hV : 0≤V := hHpos _ _
  let K := commonPrice D.q D.a
  have hK : 0≤K := by dsimp [K,commonPrice]; have := D.pars.1; have := D.frame.q_pos; positivity
  have hQ := scheduled_row_inputs hA D.k16 (show D.k=2^D.s from rfl) D.cut
  have hnq : (n:ℝ)≤D.q⁻¹ := (by exact_mod_cast hN : (n:ℝ)≤D.k).trans
    (schedule_depth_le_inverse_q D.k16 (by omega))
  have hnumer := VisitStackHstarNumerics.prices D.frame.q_pos hQ.2.2.1 hA hnq (comparison_grid_count hA D.k16 rfl).2
  have hp := hPrices basis x (selectArray r a') v z
  dsimp only at hp
  have hVal : H (nativeRead R P (x,input c x (selectArray r a'))) z=V := by rw [hInp]
  rw [hVal] at hp
  have hTransfer := fixed basis r hr R P e c he heD heI hc hObs
    (hcD.differentiable (by norm_num)) (hcI.differentiable (by norm_num))
    (smooth_mono (by norm_num) P hP) a' x z b
  have h₁ : ‖W x‖^2 ≤ K*‖v‖^2*V := hTransfer.1.trans_le
    (hp.1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hnumer.1 (sq_nonneg _)) hV))
  have h₂ : hsSq basis (fderiv ℝ (fun v=>scale s hs (W v)) x)≤K*‖v‖^2*V :=
    hTransfer.2.trans_le (hp.2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hnumer.2.1 (sq_nonneg _)) hV))
  have hx : W x=dArray C raw (lift b z)-lift b z := by
    change dArray C (C.symm (x,a')) (lift b z)-lift b z=_
    rw [hPre]
  rw [←hx]
  have hB := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (restrict_norm_sq r b) hK) hV
  have hTotal := add_le_add (h₁.trans hB) (h₂.trans hB)
  let A := 2*K*(∑j,(b j)^2)
  have hAll : ‖W x‖^2+hsSq basis (fderiv ℝ (fun a=>scale s hs (W a)) x)≤A*V :=
    hTotal.trans_eq (by dsimp only [A]; ring)
  exact hAll

#print axioms actual
end
end ColdStartV13.V0806NativeStackTransfer

#assert_standard_axioms ColdStartV13.V0806NativeStackTransfer.actual
