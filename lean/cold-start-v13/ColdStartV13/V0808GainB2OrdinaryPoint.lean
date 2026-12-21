import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainB2SelectedActual
import ColdStartV13.V0808GainB2WholeTable
import ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw

/-! Exact ordinary selected branch's B2 pointwise receiver. In contrast
to complete E₀, this uses the real compact chart of the local/entering
ray. The only call-specific input beyond exact selected program and
radius data is the already-native DiscreteH charge on its source. -/
namespace ColdStartV13.V0808GainB2OrdinaryPoint
open Set MeasureTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Total)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M)
open ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw (take)
open ColdStartV13.VisitNativeTraceRead (Slots)
open ColdStartV13.VisitNativeChronologicalBridge (label dArray selectArray relativeRadius)
open ColdStartV13.VisitTriangularTrace (Tape)
open ColdStartV13.VisitStackProgramRoutes (Reads)
open ColdStartV13.VisitStackScaledPath (Program chart weightsOk smallBlocks)
open ColdStartV13.VisitStackProgramRegularity (smooth)
open ColdStartV13.VisitStackNativeLeaves (Realized)
open ColdStartV13.VisitStackScaleConjugacy (Radii scaled)
open ColdStartV13.VisitStackArrayScale (unitRadii)
open ColdStartV13.VisitStackPhysicalJetField (nativeRead)
open ColdStartV13.VisitStackMixedScale (mixedBlocks)
open ColdStartV13.VisitStackPureGlobalFirst (DiscreteH)
open ColdStartV13.VisitPhysicalDiagonalMark (scale)
open ColdStartV13.VisitGramGeometry (hsSq)
open ColdStartV13.VisitGrid (Cube)
open ColdStartV13.VisitCoefficientWeightedTable (weighted)
open ColdStartV13.GibbsCurvature
open ColdStartV13.V0808GainB2WholeTable.Radius (physicalRadius bounds)
open ColdStartV13.V0808GainB2SelectedActual (secondC)
open ColdStartV13.V0808GainB2SelectedActual.ScheduledSlope (budget)
open scoped ContDiff ENNReal BigOperators
noncomputable section
variable {d h n : ℕ}
local notation "X" => Space d

/-- Scalar ENNReal charge, separated from the large chart elaboration. -/
private theorem charge_cap (n : ℕ) (G : ℝ≥0∞) (t H C Q a : ℝ)
    (hC : 0≤C) (ha : 0≤a) (hQ : 1≤Q)
    (hRow : t≤C*H) (hCharge : ENNReal.ofReal H≤(((n+1:ℕ):ℝ≥0∞)*G))
    (hPrice : C*((n:ℝ)+1)≤Q^99*a) :
    ENNReal.ofReal t≤ENNReal.ofReal (Q^100*a)*G := by
  have hcast : (((n+1:ℕ):ℝ≥0∞))=ENNReal.ofReal ((n:ℝ)+1) := by
    rw [←ENNReal.ofReal_natCast]
    simp only [Nat.cast_add,Nat.cast_one]
  have hpow : Q^99≤Q^100 := pow_le_pow_right₀ hQ (by decide)
  have hreal : C*((n:ℝ)+1)≤Q^100*a :=
    hPrice.trans (mul_le_mul_of_nonneg_right hpow ha)
  calc
    _ ≤ ENNReal.ofReal C*(((n+1:ℕ):ℝ≥0∞)*G) :=
      V0808GainB2WholeTable.row_charge hC G t n hRow hCharge
    _ = ENNReal.ofReal C*(ENNReal.ofReal ((n:ℝ)+1)*G) := by rw [hcast]
    _ = ENNReal.ofReal (C*((n:ℝ)+1))*G := by
      rw [←mul_assoc,ENNReal.ofReal_mul hC]
    _ ≤ _ := mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hreal) zero_le

set_option maxHeartbeats 450000 in
theorem actual (D : Data d) (H : D.H=h+1) (hn : n≤D.k)
    (R : Radii n) (P : Program X n) (hS : smooth 2 P) (hReal : Realized D.frame D.p1 R P)
    (hR : unitRadii R) (hW : weightsOk (scaled R P))
    (hmix : mixedBlocks (budget D.A D.k D.k16) R P)
    (hsmall : smallBlocks (budget D.A D.k D.k16) (scaled R P))
    (r : Slots (M D.p h) n) (hr : r.rows.Nodup) (e : Tape X n≃Tape X n)
    (he : ∀v,e v=chart P v) (heD : ContDiff ℝ 3 e) (heI : ContDiff ℝ 3 e.symm)
    (hScale : ∀j,physicalRadius (p:=D.p) (h:=h) D.q (label r j)=relativeRadius R j)
    (t : ℝ) (u : D.ClockChoice) (x z : X)
    (y : ArraySpace (Total D.p D.H+1) d) (b : Fin (M D.p h)→ℝ)
    (hb : ∑j,(b j)^2≤4) {I : Type} [Fintype I] (ε : OrthonormalBasis I ℝ X) :
    let E := VisitNativeTraceReinsertion.chart r hr e
    let q := take (grid:=D.p) (d:=d) H (x,y)
    let a' := (E q).2
    let sr : Fin (M D.p h)→ℝ := physicalRadius (p:=D.p) (h:=h) D.q
    let hs := fun k=>(bounds (h:=h) D.frame k).1.ne'
    let T := weighted t (fun k=>ENNReal.ofReal (VisitCoefficientRetainedRows.row D t u x k y z))
    (∀ q,(E q).1=q.1) →
    (∀ F : Reads X n→X→ℝ, DiscreteH D.frame (gibbs (scaledPotential D.U D.a)) R F →
      ENNReal.ofReal (F (nativeRead R P (x,selectArray r q.2)) z)≤(((n+1:ℕ):ℝ≥0∞)*T)) →
      ENNReal.ofReal (hsSq ε (fderiv ℝ
        (fun v:X=>scale sr hs (dArray E (E.symm (v,a')) (lift b z)-lift b z)) x))≤
          ENNReal.ofReal (D.q⁻¹^100*D.a)*T := by
  intro E q a' sr hs T hPos hCharge
  have hA : 90≤D.A := by have := D.hA; omega
  obtain ⟨F,hF,hF₀,hPrice⟩ :=
    V0808GainB2SelectedActual.selected hA D.k16 rfl D.cut hn D.hk D.hU D.hsc
      D.hlip D.x₀ D.hmode R P hS hReal hR hW hmix hsmall ε r hr e he heD heI sr hs hScale a' b x z
  have hX : E.symm (x,a')=q := by
    have hq₁ : q.1=x := rfl
    have hfirst : x=(E q).1 := hq₁.symm.trans (hPos q).symm
    have heq : (x,a')=E q := Prod.ext hfirst rfl
    exact (congrArg E.symm heq).trans (E.symm_apply_apply q)
  let c := secondC D.q D.a n (Fintype.card (Cube D.p))
  let p := 2+2*(n:ℝ)
  let w := ∑j,(b j)^2
  let C₀ : ℝ := c*(4*p)^2*w
  let tB : ℝ := hsSq ε (fderiv ℝ
    (fun v:X=>scale sr hs (dArray E (E.symm (v,a')) (lift b z)-lift b z)) x)
  let hTest : ℝ := F (nativeRead R P (x,selectArray r q.2)) z
  have hRow : tB≤C₀*hTest := by
    have hRow₀ : tB≤C₀*F (nativeRead R P (x,selectArray r (E.symm (x,a')).2)) z := hPrice
    rw [hX] at hRow₀
    exact hRow₀
  have hPay : ENNReal.ofReal hTest≤(((n+1:ℕ):ℝ≥0∞)*T) := hCharge F hF
  have hc : 0≤c := by
    have ha : 0<D.a := D.pars.1
    unfold c secondC V0808GainB2SelectedActual.firstC
    positivity
  have hw : 0≤w := Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have hP : 0≤p := by unfold p;positivity
  have hp : (4*p)^2≤(8*p)^2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hP' : c*(4*p)^2*w*((n:ℝ)+1)≤D.q⁻¹^99*D.a := by
    have hm := mul_le_mul (mul_le_mul_of_nonneg_left hp hc) hb hw (by positivity)
    calc
      _≤(c*(8*p)^2*4)*((n:ℝ)+1) := mul_le_mul_of_nonneg_right hm (by positivity)
      _=4*((n:ℝ)+1)*(c*(8*p)^2) := by ring
      _≤_ := V0808GainB2WholeTable.row_price D hn
  have hC₀ : 0≤C₀ := mul_nonneg (mul_nonneg hc (sq_nonneg _)) hw
  have hq₂ : D.q≤1/2 :=
    (ColdStartV13.ComparisonTableBounds.scheduled_row_inputs hA D.k16 rfl D.cut).2.2.1
  have hQ : 1≤D.q⁻¹ := (one_le_inv₀ D.frame.q_pos).2 (hq₂.trans (by norm_num))
  exact charge_cap n T tB hTest C₀ D.q⁻¹ D.a hC₀ D.pars.1.le hQ hRow hPay hP'

end
end ColdStartV13.V0808GainB2OrdinaryPoint
#assert_standard_axioms ColdStartV13.V0808GainB2OrdinaryPoint.actual
#print axioms ColdStartV13.V0808GainB2OrdinaryPoint.actual
