import ColdStartV13.VisitLocalInverseSchedule
import ColdStartV13.VisitLocalInverseDeviation
import ColdStartV13.VisitLocalInverseProducts
import ColdStartV13.VisitLocalInverseJetAssembly
import ColdStartV13.VisitLocalInverseChains

namespace ColdStartV13.VisitLocalBareMarkedJets
open Set Finset MeasureTheory InnerProductSpace ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V basisDir)
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing ColdStartV13.SmoothGibbsCurvature
open ColdStartV13.VisitGrid ColdStartV13.VisitShift ColdStartV13.VisitCoefficients
open ColdStartV13.ComparisonTableBounds ColdStartV13.ComparisonTableTree
open ColdStartV13.LocalZeroGainBlock ColdStartV13.LocalResidualNodes
open ColdStartV13.VisitLocalAugmentedClockRows ColdStartV13.VisitLocalInverseJetAssembly
open ColdStartV13.ImplicitRowBlockLift ColdStartV13.ImplicitRowTensorPadding ColdStartV13.ImplicitRowBlockHessian
open ColdStartV13.ImplicitRowLeastBudget ColdStartV13.ImplicitRowTaylor
open ColdStartV13.RegSpaceFiniteRows ColdStartV13.V13PosteriorForce
open ColdStartV13.CumulantMajorant ColdStartV13.RegSpaceForceIdentity
open ColdStartV13.ImplicitRowStarCML ColdStartV13.ImplicitRowLinearSplit
open ColdStartV13.ImplicitRowTensorSlots ColdStartV13.ImplicitRowTestedSlots
open ColdStartV13.V13GainBoundedInverse ColdStartV13.V13GainCSecondDifferential
open ColdStartV13.VisitLocalInverseChains
open ColdStartV13.VisitLocalInverseSchedule ColdStartV13.VisitLocalInverseDeviation ColdStartV13.VisitLocalInverseProducts
open scoped ContDiff InnerProduct NNReal

noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {p : ℕ} {q L r : ℝ}

theorem actual_bare_coeff (terminal : Bool) (F : Frame p q L (V ι)) (hr : 0<r)
    (hr1 : r≤1) (x : V ι) (u : ℝ) (hF : ∀ t : ℝ, 0<t → ContDiff ℝ ω (F.force t))
    (Z : Joint ι) (n : ℕ) :
    Coeff (iteratedFDeriv ℝ n (bare terminal F hr hr1 x u) Z) =
      (fun t=>-((n+1).factorial:ℝ)*rename (toEnds n)
        (coeffTensor (jet (correction terminal F hr hr1 x u) Z (n+1))) t) := by
  funext t
  let z := fun k : Fin n=>basisDir (t (.inr k))
  let w := basisDir (t (.inl true))
  have he : Fin.snoc z w = fun k : Fin (n+1)=>basisDir (t (toEnds n (.inr k))) := by
    funext k
    refine Fin.lastCases ?_ (fun i=>?_) k
    · simp [w]
    · simp [z]
  have h := congrArg (fun v : Joint ι=>v (t (.inl false)))
    (bare_iterated_apply terminal F hr hr1 x u hF Z n z w)
  change Coeff (iteratedFDeriv ℝ n (bare terminal F hr hr1 x u) Z) t = _
  rw [show Coeff (iteratedFDeriv ℝ n (bare terminal F hr hr1 x u) Z) t =
    -(iteratedFDeriv ℝ (n+1) (correction terminal F hr hr1 x u) Z (Fin.snoc z w)) (t (.inl false)) from h]
  rw [he]
  simp only [rename,coeffTensor,jet,Function.comp_apply,toEnds_inl,smul_apply,PiLp.smul_apply,smul_eq_mul]
  have hn : (((n+1).factorial : ℕ):ℝ) ≠ 0 := by positivity
  field_simp

set_option maxHeartbeats 2000000 in
/-- All derivative axes are retained while the former final Taylor axis
becomes the actual operator input. Its original physical Hessian test
is unchanged, including after taking the two marked derivatives. -/
theorem scheduled_bare_marked_jets {B K s d : ℕ}
    (hB : 90≤B) (hK : 16≤K) (hdy : K=2^s) (hCut : B^2≤K)
    {U : V (Fin d)→ℝ} {κ : ℝ} (hk : 1≤κ) (hr : 0<r) (hr1 : r≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V (Fin d)) (hmode : ∀ x,U x₀≤U x)
    (terminal : Bool) (x : V (Fin d)) {u : ℝ} (hu : u∈Icc (0:ℝ) 1)
    (Z : Joint (Fin d)) (n : ℕ) :
    let p := s*B
    let a := Precision.a B K
    let q := Precision.q B K
    let L := (Precision.bits B K s:ℝ)
    let F := ScheduledComparisonLaw.posteriorFrame hB hK hdy hCut hk hsc hU hLip x₀ hmode
    let μ := gibbs (scaledPotential U a)
    let R := physicalClockRadius p q L r
    let Y := physicalClockRows terminal F hr hr1 x u
    let H := fun w => ∑ j : Cube p, smoothHessian μ (R (.inl j)) (Y Z (.inl j))
      (WithLp.toLp 2 w) (WithLp.toLp 2 w)
    let s₀ := r*(q^2/2)
    let C := 2*(a*rowBound p q*(16*r)^(n+1)*s₀/s₀^(n+1))
    good (fun w=>Real.sqrt (blockReference (fun w=>H w/a) w))
      (Coeff (iteratedFDeriv ℝ n (bare terminal F hr hr1 x u) Z))
      ((n+1).factorial*C) := by
  intro p a q L F μ R Y H s₀ C
  have h := scheduled_correction_jets hB hK hdy hCut hk hr hr1 hU hsc hLip x₀ hmode terminal x hu Z
    (Nat.succ_pos n)
  have hForce := scheduled_force_analytic hB hK hdy hCut hk hU hsc hLip x₀ hmode
  rw [actual_bare_coeff terminal F hr hr1 x u hForce Z n]
  have hh := good_scale (-((n+1).factorial:ℝ)) (good_rename (toEnds n) h)
  simpa only [abs_neg,abs_of_nonneg (show (0:ℝ)≤(n+1).factorial by positivity)] using hh

set_option maxHeartbeats 2100000 in
/-- All Hilbert splits and weighted one-slot tests of the two actual
marked inverse correction tensors. This is the local lag inverse
part of N, in normalized physical coordinates, before the skew
term and before the visit's outer array-column selection. -/
theorem scheduled_marked_sourceN {B K s d : ℕ}
    (hB : 90≤B) (hK : 16≤K) (hdy : K=2^s) (hCut : B^2≤K)
    {U : V (Fin d)→ℝ} {κ : ℝ} (hk : 1≤κ) (hr : 0<r) (hr1 : r≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V (Fin d)) (hmode : ∀ x,U x₀≤U x)
    (terminal : Bool) (x : V (Fin d)) {u : ℝ} (hu : u∈Icc (0:ℝ) 1)
    (Z : Joint (Fin d)) :
    let p := s*B
    let a := Precision.a B K
    let q := Precision.q B K
    let L := (Precision.bits B K s:ℝ)
    let F := ScheduledComparisonLaw.posteriorFrame hB hK hdy hCut hk hsc hU hLip x₀ hmode
    let μ := gibbs (scaledPotential U a)
    let R := physicalClockRadius p q L r
    let Y := physicalClockRows terminal F hr hr1 x u
    let H := fun w => ∑ j : Cube p, smoothHessian μ (R (.inl j)) (Y Z (.inl j))
      (WithLp.toLp 2 w) (WithLp.toLp 2 w)
    let s₀ := r*(q^2/2)
    let c := fun n : ℕ=>((n+1).factorial:ℝ)*(2*(a*rowBound p q*(16*r)^(n+1)*s₀/s₀^(n+1)))
    let G := fun w : Option Bool×Fin d→ℝ=>Real.sqrt (blockReference (fun w=>H w/a) w)
    let N := sourceN terminal F hr hr1 x u
    good G (Coeff (fun z : Fin 1→Joint (Fin d)=>d₁ N Z (z 0))) ((1+2*c 0)^2*c 1) ∧
      good G (Coeff (fun z : (Fin 1⊕Fin 1)→Joint (Fin d)=>d₂ N Z (z (.inl 0)) (z (.inr 0))))
        ((1+2*c 0)^2*c 2+2*((1+2*c 0)^3*c 1*c 1)) := by
  intro p a q L F μ R Y H s₀ c G N
  let S := Joint (Fin d)
  let X := bare terminal F hr hr1 x u
  let j := J X Z
  let l := j-1
  have hl : 1+l=j := by dsimp [l]; abel
  let D₁ : (Fin 1→S)→(S→L[ℝ]S) := fun v=>d₁ X Z (v 0)
  let D₂ : ((Fin 1⊕Fin 1)→S)→(S→L[ℝ]S) := fun v=>d₂ X Z (v (.inl 0)) (v (.inr 0))
  have ha : 0<a := Precision.a_pos (by omega)
  have hs : 0<s₀ := mul_pos hr (div_pos (sq_pos_of_pos F.q_pos) two_pos)
  have hM : 0≤rowBound p q := by unfold rowBound; positivity
  have hc (n : ℕ) : 0≤c n := by dsimp [c]; positivity
  have hForce := scheduled_force_analytic hB hK hdy hCut hk hU hsc hLip x₀ hmode
  have hSm (v : S) : ‖X v‖≤1/2 :=
    scheduled_bare_small hB hK hdy hCut hk hr hr1 hU hsc hLip x₀ hmode terminal x hu v
  have hExact := sourceN_marks terminal F hr hr1 x u hForce
    (fun v=>(hSm v).trans_lt (by norm_num)) Z
  have hBare (n : ℕ) : good G (Coeff (iteratedFDeriv ℝ n X Z)) (c n) :=
    scheduled_bare_marked_jets hB hK hdy hCut hk hr hr1 hU hsc hLip x₀ hmode terminal x hu Z n
  have h0 : good G (M (X Z) : TwoEnded (I:=Option Bool×Fin d) PEmpty.{1}) (c 0) := by
    have hh := good_rename (Equiv.sumCongr (Equiv.refl Bool) (Equiv.equivOfIsEmpty (Fin 0) PEmpty.{1})) (hBare 0)
    convert hh using 1
    funext t
    simp only [M,Coeff,rename,iteratedFDeriv_zero_apply]
    rfl
  have hDev : good G (M l : TwoEnded (I:=Option Bool×Fin d) PEmpty.{1}) (2*c 0) :=
    good_inverse_deviation X Z (hc 0) (fun _=>Real.sqrt_nonneg _) (hSm Z) h0
  have hLin : good G (Coeff D₁) (c 1) := by
    convert hBare 1 using 1
    funext t
    simp [Coeff,D₁,d₁,iteratedFDeriv_one_apply]
  have hAna := ((correction_smooth terminal F hr hr1 x u hForce).fderiv_right (m:=ω) (by simp)).neg
  have hQuad : good G (Coeff D₂) (c 2) := by
    let e : Fin 2 ≃ Fin 1⊕Fin 1 := (finSumFinEquiv (m:=1) (n:=1)).symm
    have he₀ : e 0=.inl 0 := rfl
    have he₁ : e 1=.inr 0 := rfl
    have hh := good_rename (Equiv.sumCongr (Equiv.refl Bool) e) (hBare 2)
    convert hh using 1
    funext t
    change d₂ X Z (basisDir (t (.inr (.inl 0)))) (basisDir (t (.inr (.inr 0)))) _ _ = _
    rw [d₂_eq_iterated X hAna]
    rw [show Fin.snoc (fun _ : Fin 1=>basisDir (t (.inr (.inl 0)))) (basisDir (t (.inr (.inr 0)))) =
      (fun k : Fin 2=>basisDir (t (.inr (e k)))) from by
        funext k
        fin_cases k
        · exact congrArg (fun i : Fin 1⊕Fin 1=>basisDir (t (.inr i))) he₀.symm
        · exact congrArg (fun i : Fin 1⊕Fin 1=>basisDir (t (.inr i))) he₁.symm]
    rfl
  constructor
  · have hh := good_coeff_adjoint (good_sandwich (mul_nonneg (by norm_num) (hc 0)) (hc 1) hDev hLin)
    convert hh using 1
    funext t
    simp only [Coeff,hl,D₁,N]
    rw [(hExact _ 0).1]
  · have hh := good_inverse_products (mul_nonneg (by norm_num) (hc 0)) (hc 1) (hc 2) hDev hLin hQuad
    convert hh using 1
    funext t
    simp only [Coeff,hl,D₁,D₂,N]
    rw [(hExact _ _).2]

end
end ColdStartV13.VisitLocalBareMarkedJets

#print axioms ColdStartV13.VisitLocalBareMarkedJets.actual_bare_coeff
#print axioms ColdStartV13.VisitLocalBareMarkedJets.scheduled_bare_marked_jets

#print axioms ColdStartV13.VisitLocalBareMarkedJets.scheduled_marked_sourceN
