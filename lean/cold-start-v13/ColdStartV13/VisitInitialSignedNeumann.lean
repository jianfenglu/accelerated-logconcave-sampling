import ColdStartV13.VisitInitialOutputMarkedEnergy
import ColdStartV13.VisitInitialFejerSupport
import ColdStartV13.VisitArithmetic
import ColdStartV13.VisitActualPhaseMomentumL2
import ColdStartV13.VisitActualNativeMomentumEnergy
import ColdStartV13.VisitFullMomentumHeatScore
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.NoncommRing

namespace ColdStartV13.VisitInitialSignedNeumann
open MeasureTheory ProbabilityTheory Set Finset Polynomial ContinuousLinearMap InnerProductSpace
open ColdStartV13.Quadrature ColdStartV13.QuadratureExact ColdStartV13.QuadratureFit
open ColdStartV13.VisitController ColdStartV13.VisitGrid ColdStartV13.VisitArithmetic
open ColdStartV13.ClockScheduledPathRenderer ColdStartV13.VisitInitialOutputMarkedEnergy
open ColdStartV13.VisitInitialMarkedReadWeights ColdStartV13.VisitInitialFibreMarkedEnergy
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableBounds ColdStartV13.ImplicitRowMap
open ColdStartV13.VisitFullMomentumHeatScore ColdStartV13.VisitActualNativeMomentumEnergy
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ComparisonPhysicalDraws (readBlock)
open scoped ContDiff BigOperators
noncomputable section

/-- Exactly dt minus the original scaled interior Fejér measure.
Keeping the two endpoint terms gives the identical functional since
the original Fejér endpoint weights are zero. -/
def signedFejer (m : ℕ) (f : ℝ→ℝ) : ℝ :=
  (∫ t in (0:ℝ)..(1/2),f t) -
  ∑ i ∈ range ((2^m)^2+1), ((1/2:ℝ)*fejer (gridN m) i)*f (node ((2^m)^2) i/2)

theorem signed_eval_double {m : ℕ} (hm : 1≤m) (P : ℝ[X])
    (hd : P.natDegree<(2^m)^2) :
    signedFejer m (fun t=>P.eval (2*t))=0 := by
  have hi : (∫t in (0:ℝ)..(1/2),P.eval (2*t)) =
      (1/2:ℝ)*(∫v in (0:ℝ)..1,P.eval v) := by
    rw [intervalIntegral.integral_comp_mul_left (fun v=>P.eval v) (by norm_num : (2:ℝ)≠0)]
    norm_num [smul_eq_mul]
  have h := fejer_exact (n:=gridN m) P (by rwa [order_gridN m hm])
  rw [order_gridN m hm] at h
  unfold signedFejer
  rw [hi,sub_eq_zero]
  calc
    _ = (1/2:ℝ)*(∑ i ∈ range ((2^m)^2+1),fejer (gridN m) i*P.eval (node ((2^m)^2) i)) :=
      congrArg (fun z : ℝ=>(1/2:ℝ)*z) h.symm
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      dsimp only
      rw [show 2*(node ((2^m)^2) i/2)=node ((2^m)^2) i by ring]
      ring

private def fitBasis (m : ℕ) (hm : 1≤m) (i : Clock m) : ℝ[X] :=
  weightedFit (gridN m) (2^m) (Pi.single
    (⟨i.val,by rw [order_gridN m hm]; exact i.isLt⟩ : Grid (gridN m)) 1)

private theorem fitBasis_degree {m : ℕ} (hm : 1≤m) (i : Clock m) :
    (fitBasis m hm i).natDegree<2^m := by
  unfold fitBasis
  let P := weightedFit (gridN m) (2^m) (Pi.single
    (⟨i.val,by rw [order_gridN m hm]; exact i.isLt⟩ : Grid (gridN m)) (1:ℝ))
  change P.natDegree<2^m
  have hP : P∈degreeLT ℝ (2^m) := weightedFit_mem _ _ _
  by_cases h : P=0
  · simp [h]
  · exact (natDegree_lt_iff_degree_lt h).mpr (mem_degreeLT.mp hP)

def weightPoly (m : ℕ) (hm : 1≤m) (i : Clock m) : ℝ[X] :=
  C (-(1/2:ℝ)) * ∑ k ∈ range (2^m),
    C ((fitBasis m hm i).coeff k/(k+1:ℕ)) * X^(k+1)

theorem weightPoly_eval {m : ℕ} (hm : 1≤m) (i : Clock m) (v : ℝ) :
    (weightPoly m hm i).eval v=initialWeight m v i := by
  have hj : i.val<order (gridN m)+1 := by rw [order_gridN m hm]; exact i.isLt
  have hInt := integPolynomial_exact (fitBasis m hm i) (fitBasis_degree hm i) v
  have hw : initialWeight m v i=-(1/2:ℝ)*(∫w in (0:ℝ)..v,(fitBasis m hm i).eval w) := by
    simp [initialWeight,hj,fitBasis]
  rw [hw,←hInt]
  unfold weightPoly integPolynomial
  simp only [eval_mul,eval_C,eval_finsetSum,eval_pow,eval_X]
  congr 1
  apply sum_congr rfl
  intro k _
  ring

theorem weightPoly_degree {m : ℕ} (hm : 1≤m) (i : Clock m) :
    (weightPoly m hm i).natDegree≤2^m := by
  unfold weightPoly
  apply natDegree_mul_le.trans
  rw [natDegree_C,zero_add]
  apply natDegree_sum_le_of_forall_le
  intro k hk
  refine natDegree_mul_le.trans ?_
  rw [natDegree_C,zero_add,natDegree_X_pow]
  exact Nat.succ_le_of_lt (mem_range.mp hk)

/-- The original longest table still leaves room for all L factors,
with no extra condition on the degree added to the scheduled result. -/
theorem scheduled_prefix_length {A K s : ℕ} (hA : 90≤A) (hK : 16≤K)
    (hdy : K=2^s) (hCut : A^2≤K) :
    Precision.bits A K s * 2^(s*A) < (2^(s*A))^2 := by
  let M : ℕ := 2^(s*A)
  let L : ℕ := Precision.bits A K s
  obtain ⟨hp,_,_,_,_,hS,_⟩ := scheduled_row_inputs hA hK hdy hCut
  have hM : 2≤M := by
    simpa only [M,pow_one] using Nat.pow_le_pow_right (by decide : (0:ℕ)<2) hp
  have hMr : (2:ℝ)≤M := by exact_mod_cast hM
  have hs : Real.sqrt (M:ℝ)≤M := Real.sqrt_le_self_iff.mpr (Or.inr (by linarith))
  have hLt : (L:ℝ)<M := by
    by_contra! hh
    have hl : (2:ℝ)≤L := hMr.trans hh
    have h₂ : (1:ℝ)<(L:ℝ)^2 := by nlinarith only [hl,sq_nonneg ((L:ℝ)-2)]
    have h₃ : (L:ℝ)<(L:ℝ)^3 := by
      have h := mul_lt_mul_of_pos_left h₂ (show (0:ℝ)<L by linarith)
      nlinarith only [h]
    have h₄ : (L:ℝ)^3≤L := hS.trans (hs.trans hh)
    exact (not_lt_of_ge h₄) h₃
  have hn : L<M := by exact_mod_cast hLt
  change L*M<M^2
  rw [pow_two]
  exact Nat.mul_lt_mul_of_pos_right hn (by omega)

section Matrices
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "PM" => Matrix ι ι ℝ[X]
local notation "RM" => Matrix ι ι ℝ

private def bounded (A : PM) (n : ℕ) : Prop := ∀ i j,(A i j).natDegree≤n

omit [DecidableEq ι] in
private theorem mul_bounded {A B : PM} {a b : ℕ} (hA : bounded A a) (hB : bounded B b) :
    bounded (A*B) (a+b) := by
  intro i j
  rw [Matrix.mul_apply]
  apply natDegree_sum_le_of_forall_le
  intro k _
  exact natDegree_mul_le_of_le (hA i k) (hB k j)

omit [Fintype ι] [DecidableEq ι] in
private theorem neg_bounded {A : PM} {m : ℕ} (hA : bounded A m) : bounded (-A) m := by
  intro i j
  change (-(A i j)).natDegree≤m
  rw [natDegree_neg]
  exact hA i j

private theorem pow_bounded {A : PM} {m : ℕ} (hA : bounded A m) (j : ℕ) :
    bounded (A^j) (j*m) := by
  induction j with
  | zero =>
    intro i k
    by_cases h : i=k <;> simp [h]
  | succ j ih =>
    rw [pow_succ,Nat.succ_mul]
    exact mul_bounded ih hA

def weightBank (m : ℕ) (hm : 1≤m) (A : Clock m→RM) : PM :=
  fun i j=>∑ k, C (A k i j) * weightPoly m hm k

omit [Fintype ι] [DecidableEq ι] in
private theorem weightBank_degree {m : ℕ} (hm : 1≤m) (A : Clock m→RM) :
    bounded (weightBank m hm A) (2^m) := by
  intro i j
  change (∑ k, C (A k i j) * weightPoly m hm k).natDegree≤2^m
  apply natDegree_sum_le_of_forall_le
  intro k _
  refine natDegree_mul_le.trans ?_
  simpa only [natDegree_C,zero_add] using weightPoly_degree hm k

def evalBank (v : ℝ) : PM→+*RM := (Polynomial.evalRingHom v).mapMatrix

theorem eval_weightBank {m : ℕ} (hm : 1≤m) (A : Clock m→RM) (v : ℝ) :
    evalBank v (weightBank m hm A)=∑ j,(initialWeight m v j) • A j := by
  ext i j
  change (∑ k, C (A k i j) * weightPoly m hm k).eval v=_
  simp only [eval_finsetSum,eval_mul,eval_C,weightPoly_eval hm,Matrix.sum_apply,
    Matrix.smul_apply,smul_eq_mul,mul_comm]

def neumannPrefix {R : Type*} [Ring R] (A D : R) (N : ℕ) : R :=
  ∑ k∈range N,(-A)^k*D

private theorem neumannPrefix_degree {A D : PM} {m N : ℕ} (hA : bounded A m)
    (hD : bounded D m) : bounded (neumannPrefix A D N) (N*m) := by
  intro i j
  simp only [neumannPrefix,Matrix.sum_apply]
  apply natDegree_sum_le_of_forall_le
  intro k hk
  have h := mul_bounded (pow_bounded (neg_bounded hA) k) hD i j
  rw [←Nat.succ_mul] at h
  exact h.trans (Nat.mul_le_mul_right m (Nat.succ_le_of_lt (mem_range.mp hk)))

def testPoly (Q : RM) (A : PM) : ℝ[X] :=
  ∑ i : ι,∑ j : ι,C (Q i j)*A i j

def test (Q A : RM) : ℝ := ∑ i : ι,∑ j : ι,Q i j*A i j

omit [DecidableEq ι] in
private theorem test_degree (Q : RM) {A : PM} {m : ℕ} (hA : bounded A m) :
    (testPoly Q A).natDegree≤m := by
  unfold testPoly
  apply natDegree_sum_le_of_forall_le
  intro i _
  apply natDegree_sum_le_of_forall_le
  intro j _
  refine natDegree_mul_le.trans ?_
  simpa only [natDegree_C,zero_add] using hA i j

theorem eval_test (Q : RM) (A : PM) (v : ℝ) :
    (testPoly Q A).eval v=test Q (evalBank v A) := by
  simp only [testPoly,test,eval_finsetSum,eval_mul,eval_C]
  rfl

private theorem eval_neumannPrefix (A D : PM) (N : ℕ) (v : ℝ) :
    evalBank v (neumannPrefix A D N)=neumannPrefix (evalBank v A) (evalBank v D) N := by
  simp only [neumannPrefix,map_sum,map_mul,map_pow,map_neg]

/-- The complete finite noncommuting Neumann sum is canceled once,
in the true signed Fejér rule. An arbitrary frozen test Q is allowed,
so the original regression matrix is a direct specialization. -/
theorem finite_neumann_signed {m : ℕ} (hm : 1≤m) (N : ℕ)
    (hN : N*2^m<(2^m)^2) (A D : Clock m→RM) (Q : RM) :
    signedFejer m (fun t=>test Q (neumannPrefix
      (∑ j,initialWeight m (2*t) j • A j) (∑ j,initialWeight m (2*t) j • D j) N))=0 := by
  let P := testPoly Q (neumannPrefix (weightBank m hm A) (weightBank m hm D) N)
  have hP : P.natDegree<(2^m)^2 :=
    (test_degree Q (neumannPrefix_degree (weightBank_degree hm A) (weightBank_degree hm D))).trans_lt hN
  have h := signed_eval_double hm P hP
  simpa only [P,eval_test,eval_neumannPrefix,eval_weightBank] using h
end Matrices

section ActualInitial
variable {m d : ℕ} {q L : ℝ}
local notation "E" => Space d
local notation "Op" => (E→L[ℝ]E)
local notation "Mat" => Matrix (Fin d) (Fin d) ℝ
private def coordinate (T : Op) : Mat :=
  let e := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  LinearMap.toMatrix e e T.toLinearMap

theorem actual_node_force (F : Frame m q L E) (x z : E) (j : Clock m) :
    Fout F (node ((2^m)^2) j/2) x z=QF F x z j := by
  let v := node ((2^m)^2) j
  have h := initial_at_node F (identityReads m E) (x,z) j
  change x+(v/2) • initialB F (identityReads m E) v (x,z)=F.rootSolve x z j at h
  unfold Fout B QF rootRadius
  change F.force (Real.sqrt (1-(v/2)^2))
    (x+(v/2) • initialB F (identityReads m E) (2*(v/2)) (x,z))=
      F.force (Real.sqrt (1-(v/2)^2)) (F.rootSolve x z j)
  rw [show 2*(v/2)=v by ring,h]

private def atomZ (F : Frame m q L E) (x z : E) (j : Clock m) : Op :=
  fderiv ℝ (fun w=>QF F x w j) z

private def atomX (F : Frame m q L E) (x z : E) (j : Clock m) : Op :=
  fderiv ℝ (fun y=>QF F y z j) x

theorem physical_blocks (F : Frame m q L E) (x z : E) (t : ℝ)
    (hZ : ∀ j,DifferentiableAt ℝ (fun w=>QF F x w j) z)
    (hX : ∀ j,DifferentiableAt ℝ (fun y=>QF F y z j) x) :
    fderiv ℝ (B F t x) z-1=∑ j,initialWeight m (2*t) j • atomZ F x z j ∧
      fderiv ℝ (fun y=>B F t y z) x=∑ j,initialWeight m (2*t) j • atomX F x z j := by
  constructor
  · have h₀ := (hasFDerivAt_id (𝕜:=ℝ) z).add
      (HasFDerivAt.fun_sum (u:=Finset.univ) (fun j _=>(hZ j).hasFDerivAt.const_smul
        (initialWeight m (2*t) j)))
    have h := h₀.fderiv
    change fderiv ℝ (B F t x) z=1+∑ j,initialWeight m (2*t) j • atomZ F x z j at h
    rw [h]
    abel
  · have h₀ := (hasFDerivAt_const z x).add
      (HasFDerivAt.fun_sum (u:=Finset.univ) (fun j _=>(hX j).hasFDerivAt.const_smul
        (initialWeight m (2*t) j)))
    have h := h₀.fderiv
    change fderiv ℝ (fun y=>B F t y z) x=0+∑ j,initialWeight m (2*t) j • atomX F x z j at h
    simpa only [zero_add] using h

/-- Frozen on the original raw (X,Vβ) observation. The named
fibre_score theorem identifies its first score with the actual
joint likelihood for a.e. X and every momentum, so differentiating
that function identity gives the same physical score derivative. -/
def sourceQ (Λ : Measure (E×E)) [IsProbabilityMeasure Λ] (p : ℝ) (q0 : E×E) : Op :=
  (VisitSparePhysical.precisionGain p)⁻¹ •
    fderiv ℝ (fun v=>(toDual ℝ E).symm (normalizedMomentumScore (Λ.condKernel q0.1) p v)) q0.2

theorem actual_finite_trace {n : ℕ} (F : Frame m q L E) (hm : 1≤m) (N : ℕ)
    (hN : N*2^m<(2^m)^2) (Λ : Measure (E×E)) [IsProbabilityMeasure Λ] (p : ℝ)
    (b : Fin (n+1)→ℝ) (y : State d (n+1))
    (hZ : ∀ j,DifferentiableAt ℝ (fun w=>QF F y.1 w j) (readBlock (0:Fin (n+1)) y.2))
    (hX : ∀ j,DifferentiableAt ℝ (fun x=>QF F x (readBlock (0:Fin (n+1)) y.2) j) y.1) :
    let z := readBlock (0:Fin (n+1)) y.2
    let Q := coordinate (sourceQ Λ p (rawRead b y))
    signedFejer m (fun t=> test Q (neumannPrefix
      (coordinate (fderiv ℝ (B F t y.1) z-1))
      (coordinate (fderiv ℝ (fun x=>B F t x z) y.1)) N))=0 := by
  intro z Q
  let A : Clock m→Mat := fun j=>coordinate (atomZ F y.1 z j)
  let D : Clock m→Mat := fun j=>coordinate (atomX F y.1 z j)
  have h := finite_neumann_signed hm N hN A D Q
  have hA (t : ℝ) : coordinate (fderiv ℝ (B F t y.1) z-1)=
      ∑ j,initialWeight m (2*t) j • A j := by
    rw [(physical_blocks F y.1 z t hZ hX).1]
    simp only [A,coordinate,ContinuousLinearMap.toLinearMap_sum,
      ContinuousLinearMap.toLinearMap_smul,map_sum,map_smul]
  have hD (t : ℝ) : coordinate (fderiv ℝ (fun x=>B F t x z) y.1)=
      ∑ j,initialWeight m (2*t) j • D j := by
    rw [(physical_blocks F y.1 z t hZ hX).2]
    simp only [D,coordinate,ContinuousLinearMap.toLinearMap_sum,
      ContinuousLinearMap.toLinearMap_smul,map_sum,map_smul]
  simp_rw [hA,hD]
  exact h
end ActualInitial

/-- Pure noncommutative remainder. No invertibility or norm loss
is needed before the actual inverse/Neumann comparison is inserted. -/
theorem prefix_telescope {R : Type*} [Ring R] (A D : R) (N : ℕ) :
    (1+A)*neumannPrefix A D N=D-(-A)^N*D := by
  induction N with
  | zero => simp [neumannPrefix]
  | succ N ih =>
    have hstep : neumannPrefix A D (N+1)=neumannPrefix A D N+(-A)^N*D := by
      unfold neumannPrefix
      exact sum_range_succ _ _
    rw [hstep,mul_add,ih,pow_succ']
    noncomm_ring

theorem prefix_remainder {R : Type*} [Ring R] (A D Jinv : R) (N : ℕ)
    (hInv : Jinv*(1+A)=1) :
    Jinv*D-neumannPrefix A D N=Jinv*((-A)^N*D) := by
  have h := congrArg (fun z=>Jinv*z) (prefix_telescope A D N)
  rw [←mul_assoc,hInv,one_mul,mul_sub] at h
  rw [h]
  abel

#print axioms prefix_remainder
#print axioms scheduled_prefix_length
#print axioms actual_node_force
#print axioms signed_eval_double
#print axioms weightPoly_eval
#print axioms finite_neumann_signed
#print axioms physical_blocks
#print axioms actual_finite_trace

end
end ColdStartV13.VisitInitialSignedNeumann
