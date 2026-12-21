import ColdStartV13.VisitImpulseLocalClockExactRule
import ColdStartV13.VisitClockCancellation
/-! Eq. (cube) at the original u=0,z=1/2 slice: the outgoing C
uses solely W, even though the complete fitted cube also uses G. -/
open private ColdStartV13.VisitCoefficients.prim ColdStartV13.VisitCoefficients.ones from ColdStartV13.VisitCoefficients
namespace ColdStartV13.VisitImpulseLocalOriginSlice
open Finset Set
open ColdStartV13.ImplicitRowMap ColdStartV13.ComparisonTableTree
open ColdStartV13.VisitGrid ColdStartV13.VisitController ColdStartV13.VisitCoefficients
open ColdStartV13.Quadrature ColdStartV13.QuadratureReconstruct
open ColdStartV13.VisitClockCancellation ColdStartV13.LocalZeroGainBlock
open ColdStartV13.LocalResidualNodes ColdStartV13.VisitImpulseLocalLeadingClock
open ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.GaussianSobolev (V)
open scoped NNReal
noncomputable section

/-- Two original fixed tables agree on an autonomous row subsystem.
Compare their same full feedback after replacing only this subsystem. -/
theorem same_slice {ι E:Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S:Finset ι) (A:ι→ι→ℝ) (f:ι→E→E) {a L:ℝ≥0}
    (hf:∀i,LipschitzWith a (f i)) (hrow:∀i,∑ j,|A i j|≤(L:ℝ))
    (hc:a*L<1) (hA:∀i∈S,∀j∉S,A i j=0)
    (x y d e:ι→E) (hx:∀i,x i=d i+feedback A f x i)
    (hy:∀i,y i=e i+feedback A f y i) (hd:∀i∈S,d i=e i):
    ∀i∈S,x i=y i:=by
  classical
  let z:ι→E:=fun i=>if i∈S then x i else y i
  have hF(i:ι)(hi:i∈S):feedback A f z i=feedback A f x i:=by
    unfold feedback
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj:j∈S
    · simp [z,hj]
    · simp [hA i hi j hj]
  have hℓ:‖feedback A f z-feedback A f y‖≤((a:ℝ)*(L:ℝ))*‖z-y‖:=by
    simpa only [NNReal.coe_mul] using (feedback_lipschitz A f hf hrow).norm_sub_le z y
  have hpos:0≤((a:ℝ)*(L:ℝ))*‖z-y‖:=by positivity
  have hZ:‖z-y‖≤((a:ℝ)*(L:ℝ))*‖z-y‖:=by
    apply (pi_norm_le_iff_of_nonneg hpos).2
    intro i
    change ‖z i-y i‖≤_
    by_cases hi:i∈S
    · have he:z i-y i=feedback A f z i-feedback A f y i:=by
        rw [show z i=x i by simp [z,hi],hF i hi]
        rw [hx i,hy i,hd i hi]
        abel
      rw [he]
      exact (norm_le_pi_norm (feedback A f z-feedback A f y) i).trans hℓ
    · simp [z,hi,hpos]
  have hc':(a:ℝ)*(L:ℝ)<1:=by exact_mod_cast hc
  have hz:‖z-y‖=0:=by
    by_contra hne
    have hp:0<‖z-y‖:=lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    exact (not_lt_of_ge hZ) (mul_lt_of_lt_one_left hp hc')
  have hzy:z=y:=sub_eq_zero.mp (norm_eq_zero.mp hz)
  intro i hi
  simpa [z,hi] using congrFun hzy i

def mid (p:ℕ):Axis p:=⟨2^p/2,Nat.lt_succ_of_le (Nat.div_le_self _ _)⟩
def startSlice (p:ℕ):Finset (Cube p):=univ.filter fun j=>j.1=0 ∧ j.2.2=mid p

theorem startSlice_mem {p:ℕ} (j:Cube p):j∈startSlice p↔j.1=0 ∧ j.2.2=mid p:=by
  simp [startSlice]

theorem clock_node_zero (p:ℕ):node ((2^p)^2) (0:Clock p)=0:=by simp [node,angle]
theorem mid_read {p:ℕ} (hp:1≤p):node (2^p) (mid p)=1/2:=mid_node hp

theorem thetaW_start (p:ℕ) (r R L v:ℝ):
    thetaW p r (1/2) R L 0 v (1/2)= -r • dRow p R 0 v (1/2):=by
  have hz:zdRow p R 0=0:=by
    funext j
    simp [zdRow,tensor,ColdStartV13.VisitCoefficients.prim,integ,readRow,datumWeight,moments]
  rw [thetaW,hz,smul_zero,sub_zero,sub_self,zero_sub,smul_neg,neg_smul]

theorem dRow_support {p:ℕ} (hp:1≤p) (R v:ℝ) (j:Cube p) (hj:j∉startSlice p):
    dRow p R 0 v (1/2) j=0:=by
  have hn:0<(2^p:ℕ):=by positivity
  unfold dRow tensor
  change value ((2^p)^2) 0 j.1 * integ (2^p) (gradeWeight p R) v j.2.1 *
    value (2^p) (1/2) j.2.2=0
  have hc:value ((2^p)^2) 0 j.1=(if j.1=0 then 1 else 0):=by
    calc _=value ((2^p)^2) (node ((2^p)^2) (0:Clock p)) j.1:=by rw [clock_node_zero p]
         _=_:=value_at_node (pow_pos hn 2) j.1 (0:Clock p)
  have hm:value (2^p) (1/2) j.2.2=(if j.2.2=mid p then 1 else 0):=by
    rw [←mid_read hp]
    exact value_at_node hn _ _
  rw [hc,hm]
  by_cases h:j.1=0
  · have hh:j.2.2≠mid p:=fun h'=>hj ((startSlice_mem j).2 ⟨h,h'⟩)
    simp [hh]
  · simp [h]

theorem slice_coords {p:ℕ} (hp:1≤p) (q L:ℝ) (j:Cube p) (hj:j∈startSlice p):
    node ((2^p)^2) j.1=0 ∧ node (2^p) j.2.2=1/2 ∧ θAt p (q^2) L j=0:=by
  obtain ⟨hu,hz⟩:=(startSlice_mem j).1 hj
  have h₁:node (2^p) j.2.2=1/2:=hz ▸ mid_read hp
  refine ⟨hu ▸ clock_node_zero p,h₁,?_⟩
  change tilt (q^2) L (node (2^p) j.2.2)=0
  rw [h₁]
  simp [tilt]

theorem matrix_support {p:ℕ} (hp:1≤p) (q L r:ℝ)
    (i:Cube p) (hi:i∈startSlice p) (j:Cube p) (hj:j∉startSlice p):
    localMatrix p q L r i j=0:=by
  obtain ⟨hu,hz,hθ⟩:=slice_coords hp q L i hi
  change (r*tAt p (q^2) i)*thetaW p r (1/2) (q^2) L
      (node ((2^p)^2) i.1) (node (2^p) i.2.1) (node (2^p) i.2.2) j+
    (r*θAt p (q^2) L i)*thetaG p r (1/2) (q^2) L
      (node ((2^p)^2) i.1) (node (2^p) i.2.2) j=0
  rw [hu,hz,hθ,thetaW_start]
  have h:=dRow_support hp (q^2) (node (2^p) i.2.1) j hj
  change (r*tAt p (q^2) i)*((-r)*dRow p (q^2) 0 (node (2^p) i.2.1) (1/2) j)+
    (r*0)*thetaG p r (1/2) (q^2) L 0 (1/2) j=0
  rw [h]
  ring

theorem table_initial {d:ℕ} (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1)
    (x w g g':V (Fin d)) (j:Cube C.p) (hj:j∈startSlice C.p):
    C.frame.localSolve r hr hr1 x w g j=C.frame.localSolve r hr hr1 x w g' j:=by
  apply same_slice (startSlice C.p) (localMatrix C.p C.q C.L r)
    (fun k=>C.frame.force (r*scale C.p (C.q^2) C.L k))
    (C.frame.local_force_lip hr hr1) (C.frame.local_row r hr hr1) C.frame.local_contract
    (matrix_support C.p1 C.q C.L r) (d:=localRight C.p C.q C.L r x w g)
      (e:=localRight C.p C.q C.L r x w g')
  · exact C.frame.localSolve_eq r hr hr1 x w g
  · exact C.frame.localSolve_eq r hr hr1 x w g'
  · intro k hk
    simp [localRight,(slice_coords C.p1 C.q C.L k hk).2.2]
  · exact hj

/-- Original fitted terminal C at u=0 is independent of the active
momentum input, without asserting that the active momentum is fresh. -/
theorem fitted_initial {d:ℕ} (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1)
    (x w g g':V (Fin d)):
    clockRow C hr hr1 x false 0 (w,g)=clockRow C hr hr1 x false 0 (w,g'):=by
  change fittedC C.frame hr hr1 0 (x,w,g)=fittedC C.frame hr hr1 0 (x,w,g')
  unfold fittedC
  change w+(∑ j,thetaW C.p r (1/2) (C.q^2) C.L 0 1 (1/2) j • actualForce C.frame hr hr1 (x,w,g) j)=
    w+(∑ j,thetaW C.p r (1/2) (C.q^2) C.L 0 1 (1/2) j • actualForce C.frame hr hr1 (x,w,g') j)
  apply congrArg (w+·)
  apply Finset.sum_congr rfl
  intro j _
  by_cases h:j∈startSlice C.p
  · unfold actualForce
    rw [table_initial C hr hr1 x w g g' j h]
  · rw [thetaW_start]
    have hd:=dRow_support C.p1 (C.q^2) 1 j h
    change ((-r)*dRow C.p (C.q^2) 0 1 (1/2) j) • actualForce C.frame hr hr1 (x,w,g) j=
      ((-r)*dRow C.p (C.q^2) 0 1 (1/2) j) • actualForce C.frame hr hr1 (x,w,g') j
    rw [hd,mul_zero,zero_smul,zero_smul]
end
end ColdStartV13.VisitImpulseLocalOriginSlice
#print axioms ColdStartV13.VisitImpulseLocalOriginSlice.same_slice
#print axioms ColdStartV13.VisitImpulseLocalOriginSlice.fitted_initial

