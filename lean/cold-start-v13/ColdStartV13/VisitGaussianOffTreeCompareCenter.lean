import ColdStartV13.VisitGaussianOffTreeCompareVisit
import ColdStartV13.VisitStorageBridge

namespace ColdStartV13.VisitGaussianOffTreeCompareCenter
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitGrid
open ColdStartV13.VisitController ColdStartV13.VisitStorageBridge
open ColdStartV13.VisitGaussianOffTreeSolve ColdStartV13.VisitGaussianOffTreeCompareVisit
open ColdStartV13.VisitCoefficients (coefficient)
open Finset WithLp
noncomputable section
variable {p d : ℕ}
local notation "E" => V (Fin d)

private theorem cube_sum (p : ℕ) (f : Cube p → E) :
    ((allCube p).map f).sum = ∑ j,f j := by
  ext b
  let L : E →+ ℝ := (EuclideanSpace.proj b).toLinearMap.toAddMonoidHom
  change L ((List.map f (allCube p)).sum)=L (∑ j,f j)
  rw [map_list_sum,map_sum,List.map_map]
  exact allCube_sum p (fun j=>L (f j))

private theorem scale_sum {A : Type*} (a : ℝ) (xs : List A) (f : A → E) :
    (xs.map (fun j=>a • f j)).sum=a • (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons j js ih => simp only [List.map_cons,List.sum_cons,ih,smul_add]

private theorem append_old (s : State p d) (Q : Cube p→E) (hg : Good s.cfg)
    (a : Addr p × ℝ) (hm : a∈s.cfg.row.refs) :
    appendForces s Q a.1 = s.forces a.1 := by
  have ha := Scope.getRow_inside (hg.1.1 a hm)
  simp only [appendForces,ite_eq_right ha.ne]

def withRow (s : State p d) (row : Stored p d) : State p d :=
  { s with cfg:={s.cfg with row:=row} }

set_option maxHeartbeats 300000 in
/-- Every original stored grid center, after evaluating the two disjoint
stored coefficient blocks against their original old/new addresses.
This proves any later reference to an appended row uses the fitted chart, not the exact
clock surrogate center. -/
theorem grid_eq (C : Data d) (s : State C.p d) (hg : Good s.cfg)
    (h : Valid C s.cfg.row.radius (radiusRatio C s) s.cfg.row.speed)
    (S G : E) (i : Clock C.p) (j : Cube C.p) :
    let W := normalizedW C s S
    let X := center s
    let Q := forceFit C h X (W,G)
    let table := gridRows C.q C.L s.cfg (fun k=>S k) (fun k=>G k)
    center (withRow (output s table Q i) (table j)) = fit C h X (W,G) j := by
  intro W X Q table
  let r := s.cfg.row.radius
  let δ := s.cfg.row.speed
  let R := radiusRatio C s
  let t := tAt C.p R j
  let θ := θAt C.p R C.L j
  let ω := VisitShift.endpoint R
  let α := t/ω
  have hr : 0<r := radius_pos C h
  let A := coefficient C.p r δ R C.L j
  have hold :
      (s.cfg.row.refs.map (fun a => ((1-α)*a.2) • appendForces s Q a.1)).sum =
        (1-α) • readCorrection s := by
    have Eeq : (s.cfg.row.refs.map (fun a => ((1-α)*a.2) • appendForces s Q a.1)) =
        s.cfg.row.refs.map (fun a => (1-α) • (a.2 • s.forces a.1)) := by
      apply List.map_congr_left
      intro a ha
      rw [append_old s Q hg a ha,mul_smul]
    simp only [Eeq,scale_sum,readCorrection]
  have hnew :
      ((allCube C.p).map (fun k => A k • appendForces s Q (s.cfg.scope.length,Sum.inr k))).sum =
        ∑ k,A k • Q k := by
    have eq (k : Cube C.p) : appendForces s Q (s.cfg.scope.length,Sum.inr k)=Q k := by
      unfold appendForces
      rw [ite_eq_left (show ((s.cfg.scope.length,Sum.inr k) : Addr C.p).1=s.cfg.scope.length from rfl)]
      rfl
    simp only [eq,cube_sum]
  have h1 : center (withRow (output s table Q i) (table j)) =
      toLp 2 s.cfg.row.center+α • S+(r*θ) • G+
        ((1-α) • readCorrection s + ∑ k,A k • Q k) := by
    unfold center
    change toLp 2 ((table j).center)+
      (((table j).refs).map (fun a=>a.2 • appendForces s Q a.1)).sum=_
    have hctr : toLp 2 ((table j).center)=toLp 2 s.cfg.row.center+α • S+(r*θ) • G := by
      ext k
      rfl
    let old : List (Addr C.p×ℝ) := s.cfg.row.refs.map (fun a=>(a.1,(1-α)*a.2))
    let fresh : List (Addr C.p×ℝ) :=
      (allCube C.p).map (fun k=>((s.cfg.scope.length,Sum.inr k),A k))
    have ht : (table j).refs=old++fresh := rfl
    rw [hctr,ht,List.map_append,List.sum_append]
    change _+((old.map (fun a=>a.2 • appendForces s Q a.1)).sum+
      (fresh.map (fun a=>a.2 • appendForces s Q a.1)).sum)=_
    rw [show (old.map (fun a=>a.2 • appendForces s Q a.1)).sum=(1-α) • readCorrection s from
      (by simpa only [old,List.map_map,Function.comp_def] using hold),
      show (fresh.map (fun a=>a.2 • appendForces s Q a.1)).sum=∑ k,A k • Q k from
      (by simpa only [fresh,List.map_map,Function.comp_def] using hnew)]
  have hW : (r*t) • W = α • (S-readCorrection s) := by
    have he : (r*t)*(r*ω)⁻¹=α := by
      calc
        _ = (r*r⁻¹)*(t*ω⁻¹) := by rw [mul_inv];ring
        _ = α := by rw [mul_inv_cancel₀ hr.ne',one_mul,show α=t/ω from rfl,div_eq_mul_inv]
    change (r*t) • ((r*ω)⁻¹ • (S-readCorrection s)) = _
    rw [smul_smul,he]
  rw [h1,fit_eq]
  change _ = X+(r*t) • W+(r*θ) • G+(∑ k,A k • Q k)
  rw [hW]
  simp only [X,center,sub_smul,one_smul,smul_sub]
  abel
/-- Immediate outputs change only stored speed, not the solved center. -/
theorem output_eq (C : Data d) (s : State C.p d) (hg : Good s.cfg)
    (h : Valid C s.cfg.row.radius (radiusRatio C s) s.cfg.row.speed)
    (S G : E) (i : Clock C.p) :
    let W := normalizedW C s S
    let X := center s
    let Q := forceFit C h X (W,G)
    let table := gridRows C.q C.L s.cfg (fun k=>S k) (fun k=>G k)
    center (output s table Q i) = fit C h X (W,G) (outIndex i) :=
  grid_eq C s hg h S G i (outIndex i)

end
end ColdStartV13.VisitGaussianOffTreeCompareCenter
#print axioms ColdStartV13.VisitGaussianOffTreeCompareCenter.grid_eq
#print axioms ColdStartV13.VisitGaussianOffTreeCompareCenter.output_eq
