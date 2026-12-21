import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808InitialNativeWeightedPhysicalPoint
import ColdStartV13.V0808InitialHEBRootStarTable

/-! Actual initial high weighted read against the sharp ordinary
three-port test. The supplied D is the existing fitted root; its
uniqueness at B_t pins the same inverse as in the actual N. -/
namespace ColdStartV13.V0808InitialHEBWeightedRay
open Set MeasureTheory ProbabilityTheory InnerProductSpace
open scoped ENNReal RealInnerProductSpace
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitInitialOutputMarkedEnergy (B)
open ColdStartV13.VisitStackPureInitialRowPrice (initialGram)
open ColdStartV13.V0808InitialNativePrior (prior)
open ColdStartV13.V0808InitialNativeHessian (hess matrix)
open ColdStartV13.V0808InitialNativeSideHeat (potential)
open ColdStartV13.V0808InitialNativeAugmentedHessian (hNRoot)
open ColdStartV13.V0808InitialNativeMultiplier (multiplier)
open ColdStartV13.VisitScheduledInverseScore (priceC)
open ColdStartV13.V0808InitialHEBRootStarTable (V star)
open ColdStartV13.HeatFlowVelocity (heatPotential heatPotential_eq_smoothed)
open ColdStartV13.FisherHeatPointwise (logDensity)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "Q" => (X×(X×X))

def gram (C : Data d) (q : Q) : ℝ≥0∞ :=
  ENNReal.ofReal (initialGram C.frame (prior C) (q.1,q.2.1) q.2.2 q.2.2)

def cost (C : Data d) (t : ℝ) (q : Q) : ℝ≥0∞ :=
  star C t q+ENNReal.ofReal ((12*priceC C.q)^2*C.a)*gram C q

theorem exact_base (C : Data d) {t : ℝ} (ht : t∈Icc 0 (1/2)) (x z₀ z : X) :
    ENNReal.ofReal ⟪z,matrix C t (x+t • B C.frame t x z₀) z⟫_ℝ =
      star C t (x,(z₀,z)) := by
  let y := x+t • B C.frame t x z₀
  have hδ : 0<1-t^2 := by nlinarith only [ht.1,ht.2,mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
  change ENNReal.ofReal ⟪z,matrix C t y z⟫_ℝ=
    ENNReal.ofReal (fderiv ℝ (fderiv ℝ (V C t)) y z z)
  have hV : V C t=heatPotential (prior C) (1-t^2) :=
    (heatPotential_eq_smoothed (prior C) hδ).symm
  have hneg : V C t=-(logDensity (prior C) (1-t^2)) := hV
  rw [(V0808InitialNativeHessian.actual C ht y).2.1,hneg]
  have he : fderiv ℝ (-(logDensity (prior C) (1-t^2))) =
      -(fderiv ℝ (logDensity (prior C) (1-t^2))) := funext (fun _=>fderiv_neg)
  simp only [he,fderiv_neg,neg_apply,hess]

theorem actual (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (D : X→X≃X) (hD : ∀x z,D x z=B C.frame t x z)
    {s : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (x z₀ z : X) {r : ℝ} (hr : r∈Icc 0 1) :
    let w := D x z₀
    let J := potential C t w
    let hJ := (V0808InitialNativeSideHeat.actual C ht w).1
    let N := multiplier D s w
    ENNReal.ofReal (‖hNRoot J hJ N x (r • z)‖^2)≤cost C t (x,(z₀,z)) := by
  intro w J hJ N
  obtain ⟨D',hD',hPaid⟩ := V0808InitialNativeWeightedRootPoint.actual C ht
  have hSame : D'=D := funext (fun x=>Equiv.ext (fun z=>(hD' x z).trans (hD x z).symm))
  subst D'
  let Q₀ := inner ℝ z (matrix C t (x+t • B C.frame t x z₀) z)
  let Q₁ := initialGram C.frame (prior C) (x,z₀) z z
  let c := (12*priceC C.q)^2*C.a
  have hc : 0≤c := mul_nonneg (sq_nonneg _) C.pars.1.le
  have hp (a : ℝ) : ‖hNRoot J hJ N x (a • z)‖^2≤a^2*(Q₀+c*Q₁) := by
    have h := hPaid s hs w x z a
    change ‖hNRoot J hJ N x (a • z)‖^2≤a^2*
      (inner ℝ z (matrix C t (x+t • w) z)+c*initialGram C.frame (prior C) (x,(D x).symm w) z z) at h
    have hz : (D x).symm w=z₀ := (D x).symm_apply_apply z₀
    have hw : inner ℝ z (matrix C t (x+t • w) z)=Q₀ :=
      congrArg (fun u=>inner ℝ z (matrix C t (x+t • u) z)) (hD x z₀)
    rwa [hz,hw] at h
  have hQ : 0≤Q₀+c*Q₁ := by
    simpa only [one_pow,one_mul] using (sq_nonneg ‖hNRoot J hJ N x ((1:ℝ) • z)‖).trans (hp 1)
  have hR : r^2≤1 := (pow_le_pow_left₀ hr.1 hr.2 2).trans_eq (by norm_num)
  have hP := (hp r).trans (mul_le_of_le_one_left hQ hR)
  calc
    _ ≤ ENNReal.ofReal (Q₀+c*Q₁) := ENNReal.ofReal_le_ofReal hP
    _ ≤ ENNReal.ofReal Q₀+ENNReal.ofReal (c*Q₁) := ENNReal.ofReal_add_le
    _ = _ := by
      rw [ENNReal.ofReal_mul hc,show ENNReal.ofReal Q₀=star C t (x,(z₀,z)) from exact_base C ht x z₀ z] ; rfl

end
end ColdStartV13.V0808InitialHEBWeightedRay

#assert_standard_axioms ColdStartV13.V0808InitialHEBWeightedRay.exact_base
#assert_standard_axioms ColdStartV13.V0808InitialHEBWeightedRay.actual
#print axioms ColdStartV13.V0808InitialHEBWeightedRay.exact_base
#print axioms ColdStartV13.V0808InitialHEBWeightedRay.actual
