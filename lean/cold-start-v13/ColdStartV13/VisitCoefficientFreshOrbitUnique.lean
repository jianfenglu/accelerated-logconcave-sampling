import ColdStartV13.VisitCoefficientZeroSkewOrbit
import Mathlib.Analysis.ODE.ExistUnique
namespace ColdStartV13.VisitCoefficientFreshOrbitUnique
open Set Finset MeasureTheory Real
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitShift
open ColdStartV13.VisitCoefficientZeroSkewOrbit
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing ColdStartV13.GainSkewScalar
open scoped ContDiff
noncomputable section
variable {d:ℕ}
local notation "E"=>Space d
local notation "Z"=>E×E

theorem flow_unique (v:Z→Z) (hv:ContDiff ℝ 1 v) (f g:ℝ→Z) (h0:f 0=g 0)
    (hf:∀t∈Icc (0:ℝ) 1,HasDerivAt f (v (f t)) t)
    (hg:∀t∈Icc (0:ℝ) 1,HasDerivAt g (v (g t)) t) :
    Set.EqOn f g (Icc (0:ℝ) 1) := by
  have cf:ContinuousOn f (Icc (0:ℝ) 1):=fun t ht=>(hf t ht).continuousAt.continuousWithinAt
  have cg:ContinuousOn g (Icc (0:ℝ) 1):=fun t ht=>(hg t ht).continuousAt.continuousWithinAt
  have cs:IsCompact (f '' (Icc (0:ℝ) 1) ∪ g '' (Icc (0:ℝ) 1)):=(isCompact_Icc.image_of_continuousOn cf).union (isCompact_Icc.image_of_continuousOn cg)
  obtain ⟨R,hR⟩:=(Metric.isBounded_iff_subset_closedBall (0:Z)).1 cs.isBounded
  let K:=Metric.closedBall (0:Z) R
  obtain ⟨L,hL⟩:=hv.contDiffOn.exists_lipschitzOnWith (by decide) (convex_closedBall (0:Z) R) (isCompact_closedBall (0:Z) R)
  apply ODE_solution_unique_of_mem_Icc_right (v:=fun _=>v) (s:=fun _=>K) (K:=L) (fun _ _=>hL) cf
    (fun t ht=>(hf t ⟨ht.1,ht.2.le⟩).hasDerivWithinAt) _ cg (fun t ht=>(hg t ⟨ht.1,ht.2.le⟩).hasDerivWithinAt) _ h0
  · intro t ht;exact hR (Or.inl ⟨t,⟨ht.1,ht.2.le⟩,rfl⟩)
  · intro t ht;exact hR (Or.inr ⟨t,⟨ht.1,ht.2.le⟩,rfl⟩)

def refV (C:Data d) (r:ℝ) (x:E) (S:Z→ℝ→E) (φ:E≃E) (z:Z) :=
  let s:=endpoint (C.q^2)
  let μ:=gibbs (scaledPotential C.U C.a)
  let M:= -((fderiv ℝ φ.symm (φ z.1)).comp (fderiv ℝ (fun y=>S (y,z.1) s) x))
  (1/2:ℝ) • (M z.2,meanForce μ (scaledPotential C.U C.a) r x-
      axisForce μ (scaledPotential C.U C.a) r x s (φ z.1))

theorem ref_eq (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1) (x:E) (S:Z→ℝ→E) (φ:E≃E)
    (hS:ODE C r (endpoint (C.q^2)) S) (hφ:∀w,φ w=S (x,w) (endpoint (C.q^2))) :
    refV C r x S φ=velocity C x hr hr1 := by
  obtain ⟨hM,he⟩:=VisitCoefficientZeroSkewOrbit.read C hr hr1 x S hS φ hφ
  funext z
  simp [refV,velocity,driftV,hM,he,ContinuousLinearMap.comp_apply]

theorem physical_unique (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1) (x:E)
    (S S':Z→ℝ→E) (φ φ':E≃E) (Ψ Φ:ℝ→Z→Z)
    (hS:ODE C r (endpoint (C.q^2)) S) (he:∀w,φ w=S (x,w) (endpoint (C.q^2)))
    (hS':ODE C r (endpoint (C.q^2)) S') (he':∀w,φ' w=S' (x,w) (endpoint (C.q^2)))
    (h0:∀z,Ψ 0 z=z) (h0':∀z,Φ 0 z=z)
    (hΨ:∀t∈Icc (0:ℝ) 1,∀z,HasDerivAt (fun s=>Ψ s z) (refV C r x S φ (Ψ t z)) t)
    (hΦ:∀t∈Icc (0:ℝ) 1,∀z,HasDerivAt (fun s=>Φ s z) (refV C r x S' φ' (Φ t z)) t) :
    φ=φ' ∧ ∀t∈Icc (0:ℝ) 1,Ψ t=Φ t := by
  have eq1:=ref_eq C hr hr1 x S φ hS he
  have eq2:=ref_eq C hr hr1 x S' φ' hS' he'
  rw [eq1] at hΨ
  rw [eq2] at hΦ
  constructor
  · apply Equiv.ext
    intro w
    exact ((VisitCoefficientZeroSkewOrbit.read C hr hr1 x S hS φ he).2 w).symm.trans
      ((VisitCoefficientZeroSkewOrbit.read C hr hr1 x S' hS' φ' he').2 w)
  · intro t ht
    funext z
    exact flow_unique (velocity C x hr hr1) (genuine_velocity C hr hr1 x).1 _ _ ((h0 z).trans (h0' z).symm)
      (fun t ht=>hΨ t ht z) (fun t ht=>hΦ t ht z) ht
end
end ColdStartV13.VisitCoefficientFreshOrbitUnique
#print axioms ColdStartV13.VisitCoefficientFreshOrbitUnique.physical_unique
