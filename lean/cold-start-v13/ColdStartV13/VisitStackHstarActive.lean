import ColdStartV13.VisitStackDiscreteAmbientMatch

open Set MeasureTheory Finset
open scoped BigOperators
open ColdStartV13.GaussianSobolev ColdStartV13.VisitGrid ColdStartV13.VisitInitialFejerSupport
open ColdStartV13.VisitStackAmbientCurvature ColdStartV13.VisitStackAmbientExtension
namespace ColdStartV13.VisitStackHstarActive
noncomputable section
variable {d p n:ℕ}
local notation "E"=>V (Fin d)

/-- The manuscript's H_* uses the active discrete initial table, the
distinct endpoint, t² times the marked initial curvature, and exactly
one input/flow/output completion of each genuine local block. -/
def Hstar (U:E→ℝ) (a:ℝ) (T:Tape d p n) (v:E):ℝ:=
  (∑ j∈activeRoots p,energy U a (T.rootRow j) v)+energy U a T.endpoint v+
    T.t^2*energy U a T.initialAt v+
    ∑ i,((∑ j,energy U a (T.localRow i j) v)+energy U a (T.localInput i) v+
      energy U a (T.localOutput i) v+∫ b in 0..T.duration i,energy U a (T.flow i b) v)

theorem discrete_le_Hstar (U:E→ℝ) (a:ℝ) (T:Tape d p n)
    (hPos:∀P v,0≤energy U a P v) (z:E):
    discreteEnergy U a T (activeRoots p) z≤Hstar U a T z:=by
  have hL(i:Fin n):(∑j,energy U a (T.localRow i j) z)≤
       (∑j,energy U a (T.localRow i j) z)+energy U a (T.localInput i) z+
           energy U a (T.localOutput i) z+∫ b in 0..T.duration i,energy U a (T.flow i b) z:=by
    have hF:0≤∫b in 0..T.duration i,energy U a (T.flow i b) z:=
      intervalIntegral.integral_nonneg (T.duration_nonneg i) (fun b _=>hPos _ _)
    linarith only [hF,hPos (T.localInput i) z,hPos (T.localOutput i) z]
  have hS:=sum_le_sum (fun i (_:i∈(univ:Finset (Fin n)))=>hL i)
  unfold Hstar discreteEnergy
  linarith only [hS,hPos T.endpoint z,mul_nonneg (sq_nonneg T.t) (hPos T.initialAt z)]

theorem Hstar_le_full (U:E→ℝ) (a:ℝ) (T:Tape d p n)
    (hPos:∀P v,0≤energy U a P v) (z:E):
    Hstar U a T z≤tableEnergy U a T z:=by
  have hR:(∑ j∈activeRoots p,energy U a (T.rootRow j) z)≤∑ j,energy U a (T.rootRow j) z:=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _=>hPos _ _)
  unfold Hstar tableEnergy
  linarith only [hR]

theorem point_add (U:E→ℝ) (a:ℝ) (P:Point d) (hPos:∀z,0≤energy U a P z) (v w:E):
    energy U a P (v+w)≤2*energy U a P v+2*energy U a P w:=by
  have hPara:energy U a P (v+w)+energy U a P (v-w)=2*energy U a P v+2*energy U a P w:=by
    unfold energy
    simp only [map_add,map_sub,_root_.add_apply,_root_.sub_apply]
    ring
  linarith only [hPara,hPos (v-w)]

theorem Hstar_add (U:E→ℝ) (a:ℝ) (T:Tape d p n)
    (hPos:∀P v,0≤energy U a P v)
    (hInt:∀i v,IntervalIntegrable (fun b=>energy U a (T.flow i b) v) volume 0 (T.duration i))
    (v w:E):Hstar U a T (v+w)≤2*Hstar U a T v+2*Hstar U a T w:=by
  have hP(P:Point d):energy U a P (v+w)≤2*energy U a P v+2*energy U a P w:=
    point_add U a P (hPos P) v w
  have hsum {J:Type} (s:Finset J) (P:J→Point d):
      (∑j∈s,energy U a (P j) (v+w))≤2*(∑j∈s,energy U a (P j) v)+2*(∑j∈s,energy U a (P j) w):=by
    calc
      _ ≤ ∑j∈s,(2*energy U a (P j) v+2*energy U a (P j) w) := sum_le_sum (fun j _=>hP (P j))
      _ = _ := by rw [sum_add_distrib,mul_sum,mul_sum]
  let L:=fun (z:E) (i:Fin n)=>
    (∑j,energy U a (T.localRow i j) z)+energy U a (T.localInput i) z+
      energy U a (T.localOutput i) z+∫ b in 0..T.duration i,energy U a (T.flow i b) z
  have hf(i:Fin n):(∫b in 0..T.duration i,energy U a (T.flow i b) (v+w))≤
        2*(∫b in 0..T.duration i,energy U a (T.flow i b) v)+
        2*(∫b in 0..T.duration i,energy U a (T.flow i b) w):=by
    calc
      _ ≤ ∫b in 0..T.duration i,(2*energy U a (T.flow i b) v+2*energy U a (T.flow i b) w) :=
        intervalIntegral.integral_mono_on (T.duration_nonneg i) (hInt i (v+w))
          (((hInt i v).const_mul 2).add ((hInt i w).const_mul 2)) (fun b _=>hP (T.flow i b))
      _ = _ := by rw [intervalIntegral.integral_add ((hInt i v).const_mul 2) ((hInt i w).const_mul 2),
        intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  have hL(i:Fin n):L (v+w) i≤2*L v i+2*L w i:=by
    unfold L
    linarith only [hsum univ (T.localRow i),hP (T.localInput i),hP (T.localOutput i),hf i]
  have hS:(∑i,L (v+w) i)≤2*(∑i,L v i)+2*(∑i,L w i):=by
    calc
      _ ≤ ∑i,(2*L v i+2*L w i) := sum_le_sum (fun i _=>hL i)
      _ = _ := by rw [sum_add_distrib,mul_sum,mul_sum]
  have hI:=mul_le_mul_of_nonneg_left (hP T.initialAt) (sq_nonneg T.t)
  change (∑j∈activeRoots p,energy U a (T.rootRow j) (v+w))+energy U a T.endpoint (v+w)+
       T.t^2*energy U a T.initialAt (v+w)+(∑i,L (v+w) i)≤_
  change _≤2*((∑j∈activeRoots p,energy U a (T.rootRow j) v)+energy U a T.endpoint v+
       T.t^2*energy U a T.initialAt v+(∑i,L v i))+
    2*((∑j∈activeRoots p,energy U a (T.rootRow j) w)+energy U a T.endpoint w+
       T.t^2*energy U a T.initialAt w+(∑i,L w i))
  linarith only [hsum (activeRoots p) T.rootRow,hP T.endpoint,hI,hS]

theorem Hstar_nonneg (U:E→ℝ) (a:ℝ) (T:Tape d p n)
    (hPos:∀P v,0≤energy U a P v) (v:E):0≤Hstar U a T v:=by
  apply le_trans (b:=discreteEnergy U a T (activeRoots p) v)
  · unfold discreteEnergy
    exact add_nonneg (sum_nonneg (fun j _=>hPos (T.rootRow j) v))
      (sum_nonneg (fun i _=>sum_nonneg (fun j _=>hPos (T.localRow i j) v)))
  · exact discrete_le_Hstar U a T hPos v

end
end ColdStartV13.VisitStackHstarActive
#print axioms ColdStartV13.VisitStackHstarActive.Hstar_add
#print axioms ColdStartV13.VisitStackHstarActive.discrete_le_Hstar
