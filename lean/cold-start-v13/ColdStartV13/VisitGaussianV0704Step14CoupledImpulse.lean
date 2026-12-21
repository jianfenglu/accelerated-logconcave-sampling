import ColdStartV13.VisitGaussianV0704ConditionedTape
import ColdStartV13.VisitGaussianV0704Step12ComparisonLaw
import ColdStartV13.VisitGaussianPhysicalImpulseJoin

namespace ColdStartV13.VisitGaussianV0704Step14CoupledImpulse
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitController
open ColdStartV13.VisitGaussianOffTreeCompareVisit ColdStartV13.VisitGaussianOffTreeHistoryState
open ColdStartV13.VisitGaussianPhysicalImpulseJoin ColdStartV13.VisitGaussianPhysicalBranch
open ColdStartV13.VisitGaussianV0704Step09Chronology ColdStartV13.VisitGaussianV0704Step12ComparisonLaw
open ColdStartV13.ComparisonTableRead ColdStartV13.ComparisonTableTree
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitRankOneGaussian
open ColdStartV13.VisitProjectionWeights ColdStartV13.VisitProjectionCache ColdStartV13.VisitCacheController
open ColdStartV13.VisitGaussianSupply
open ColdStartV13.VisitGaussianInitialMismatch (rms)
open MeasureTheory ProbabilityTheory WithLp
noncomputable section
variable {d : ℕ}
local notation "E" => V (Fin d)

def executable (C : Data d) (g : Vec d→Vec d) (X P : E)
    (b : ℝ) (t : ℕ) (g₁ g₂ : ℝ) : Realization d→E :=
  actualImpulse C g (CNoise C P t g₁ g₂) b (fun _=>X) (fun _=>P) (CRoot C P t g₁ g₂)

def comparison (C : Data d) (B : ClockBank d) (X P : E)
    (b : ℝ) (t : ℕ) (g₁ g₂ : ℝ) : Realization d→E :=
  compareImpulse C B (CNoise C P t g₁ g₂) b (fun _=>X) (fun _=>P) (CRoot C P t g₁ g₂)

/-- Exact cache-backed physical executable (not a newly defined
algorithm) uses the same formally solved native visits. -/
theorem executable_eq (C : Data d) (g : Vec d→Vec d) (X P : E)
    (b : ℝ) (t : ℕ) (g₁ g₂ : ℝ) (w : Realization d) :
    let a:=CArray C P t g₁ g₂ w
    let cache:=cacheFromProjected (physicalWeights C.p (C.k/2)) (rowList a)
    executable C g X P b t g₁ g₂ w=
      P-b • toLp 2 (cachePhysicalRun C.q C.L (C.k/2-1) (ofLp X) cache.1 g cache.2
        ((VisitGaussianSupply.source w).step C.p t).fresh).value.value := by
  intro a cache
  let fresh := ((VisitGaussianSupply.source w).step C.p t).fresh
  have hRoot : cache.1=ofLp (rootDraw C a) := VisitGaussianV0704Step08CacheRead.root a
  have hRun := cachePhysicalRun_exact C.p1 C.q C.L (C.k/2-1) (ofLp X) cache.1 g cache.2 fresh
  have hRootRun := congrArg
    (fun z : Vec d=>physicalTraverse C.q C.L (C.k/2-1) (ofLp X) z g (cacheNoise cache.2 fresh)) hRoot
  exact congrArg (fun r : VisitController.Result d=>P-b • (toLp 2 r.value : E)) (hRun.trans hRootRun).symm

private theorem sq_rms (μ : Measure (Realization d)) {f : Realization d→E} (hf : MemLp f 2 μ) :
    (∫ z,‖f z‖^2 ∂μ)=(rms μ f)^2 := by
  have hp : (0:ℝ)≤∫ z,‖f z‖^2 ∂μ:=integral_nonneg (fun _=>sq_nonneg _)
  have hh:=hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)
  simp only [ENNReal.toReal_ofNat,Real.rpow_two] at hh
  rw [rms,hh,ENNReal.toReal_ofReal (Real.rpow_nonneg hp _),←one_div,←Real.sqrt_eq_rpow,Real.sq_sqrt hp]

set_option maxHeartbeats 350000 in
/-- The whole original fixed-input impulse coupling, at the exact
cache-backed executable and canonical comparison marginals. The
remaining weighted-maximum proof only has to supply the actual
terminal force envelopes stated in hLeaf. -/
theorem from_native_leaves (C : Data d) (B : ClockBank d) (bank : GenuineBank C B)
    (g : Vec d→Vec d) (X P : E) (b : ℝ) (t : ℕ) (g₁ g₂ : ℝ) {err : ℝ} (_hErr : 0≤err)
    (hLeaf : ∀ j∈frontier C.p (C.k/2-1),
      let f := fun w : Realization d=>
        let Z:=CRoot C P t g₁ g₂ w
        let n:=CNoise C P t g₁ g₂ w
        (toLp 2 (g (execAt C g n X Z j.1.1 j.1.2).row.center) : E)-
          C.frame.physicalForce X Z (Wmap C B n X Z) (Gmap C n) j.1.1 j.1.2
      MemLp f 2 (baseMeasure d) ∧ rms (baseMeasure d) f≤err) :
    let a:=executable C g X P b t g₁ g₂
    let c:=comparison C B X P b t g₁ g₂
    let J:=lift (actualDirection C.p (C.k/2) g₁ g₂)
    let μ:=(stdGaussian (A C)).map (replaceProjection J P)
    HasLaw c ((μ.prod (stdGaussian (A C))).map (ideal C b X P)) (baseMeasure d) ∧
      AEMeasurable a (baseMeasure d) ∧
      Integrable (fun w=>‖a w-c w‖^2) (baseMeasure d) ∧
      (∫ w,‖a w-c w‖^2 ∂(baseMeasure d))≤(|b| *err)^2 := by
  intro a c J μ
  have hC : HasLaw c ((μ.prod (stdGaussian (A C))).map (ideal C b X P)) (baseMeasure d) :=
    VisitGaussianV0704Step12ComparisonLaw.actual C B bank X P b t g₁ g₂
  have hE := VisitGaussianPhysicalImpulseJoin.actual (baseMeasure d) C B g
    (CNoise C P t g₁ g₂) b (fun _=>X) (fun _=>P) (CRoot C P t g₁ g₂) hLeaf
  let D := fun w=>a w-c w
  change MemLp D 2 (baseMeasure d) ∧ rms (baseMeasure d) D≤|b| *err at hE
  have hMeas : AEMeasurable a (baseMeasure d) := by
    have e : a=D+c := by funext w;exact (sub_add_cancel (a w) (c w)).symm
    rw [e]
    exact hE.1.aemeasurable.add hC.aemeasurable
  have hI := (memLp_two_iff_integrable_sq_norm hE.1.aestronglyMeasurable).mp hE.1
  refine ⟨hC,hMeas,hI,?_⟩
  change (∫ w,‖D w‖^2 ∂(baseMeasure d))≤_
  rw [sq_rms (baseMeasure d) hE.1]
  exact pow_le_pow_left₀ ENNReal.toReal_nonneg hE.2 2

end
end ColdStartV13.VisitGaussianV0704Step14CoupledImpulse
#print axioms ColdStartV13.VisitGaussianV0704Step14CoupledImpulse.executable_eq
#print axioms ColdStartV13.VisitGaussianV0704Step14CoupledImpulse.from_native_leaves
