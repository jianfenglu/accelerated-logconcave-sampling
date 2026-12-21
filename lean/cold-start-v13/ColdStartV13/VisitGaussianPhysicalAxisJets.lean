import ColdStartV13.VisitGaussianTensorSplits
namespace ColdStartV13.VisitGaussianPhysicalAxisJets
open Set Finset MeasureTheory
open ColdStartV13.GaussianSobolev ColdStartV13.GaussianSobolevGrowth ColdStartV13.ClockMatrixInverse
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open ColdStartV13.ImplicitRowTensorSlots ColdStartV13.ImplicitRowTestedSlots ColdStartV13.ImplicitRowStars ColdStartV13.ClockAllSlotMatrixProduct
open ColdStartV13.VisitGaussianAdmissible ColdStartV13.VisitGaussianOperator ColdStartV13.VisitGaussianPhysicalOutput ColdStartV13.VisitGaussianTensorSplits
open ColdStartV13.ClockActualAxisWeightedEndpoints (units)
open ColdStartV13.ClockActualAxisWeightedWitness ColdStartV13.ClockAxisEndpoint
open scoped ContDiff
noncomputable section
variable {ι L R:Type} [Fintype ι] [DecidableEq ι] [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R] [Nonempty L] [Nonempty R]
local notation "E"=>V ι
abbrev Ends:=PUnit.{1}⊕PUnit.{1}
def matrixField (A:ι→ι→E→ℝ):Field Ends ι:=fun t=>A (t (.inl PUnit.unit)) (t (.inr PUnit.unit))

private theorem bank_matrix (ρ:ℝ) (A:ι→ι→E→ℝ) (n:ℕ) (w:E):
    (fun a=>bank ρ (matrixField A) n a w)=rename (Equiv.sumAssoc (Fin n) PUnit.{1} PUnit.{1}) (matrixTensor (jetMatrix ρ w A n)):=rfl

private theorem centred_factorial (j n N:ℕ) (hn:n≤N):
    (n+j+1).factorial≤(j+1).factorial*(N+j+1)^n:=by
  induction n with
  | zero=>simp
  | succ n ih=>
    rw [show n+1+j+1=(n+j+1)+1 by omega,Nat.factorial_succ,pow_succ',←mul_assoc]
    have hfac:=Nat.mul_le_mul (show (n+j+1)+1≤N+j+1 by omega) (ih (by omega))
    exact hfac.trans_eq (by ac_rfl)

set_option maxHeartbeats 800000 in
/-- Every nontrivial split of every mixed spatial derivative of the two actual
physical Jacobians is a Gaussian Sobolev multiplier. There is no unknown
analytic norm, no deterministic restriction on the test, and no ambient dimension. -/
theorem physical_axis_jet {U:E→ℝ} {κ a r s:ℝ}
    (hk:1≤κ) (ha:0<a) (hr:0<r) (hr1:r≤1) (hU:ContDiff ℝ 1 U)
    (hsc:StrongConvexOn univ κ⁻¹ U) (hLip:∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀:E) (hmode:∀ x,U x₀≤U x) (hs:0<s) (hs1:s<1) (hSmall:a*(r*s)^2≤1/8)
    (S:(E×E)→ℝ→E) (hS:∀ p,S p 0=p.2 ∧ ∀ t∈Icc 0 s, HasDerivWithinAt (S p)
      (-r • meanForce (gibbs (scaledPotential U a)) (scaledPotential U a)
        (r*Real.sqrt (1-t^2)) (p.1+(r*t) • S p t)) (Icc 0 s) t)
    (x:E) (q:Option Unit) (j N:ℕ) (e:(Fin j⊕Ends)≃R⊕L)
    {Λ:ℝ} (hΛ:0<Λ) (hN:16*(N:ℝ)*(N+j+1)≤Λ):
    let ρ:=Real.sqrt (1-s^2)/2
    let G:=fun x w=>S (x,w) s-w
    let A:=matrixField (jacMat G q x)
    let C:=units q r*(16*a*r^2*s)*((j+1).factorial:ℝ)*8^j
    Operator ρ Λ N 0 (2*C) (cut e (bank ρ A j)):=by
  intro ρ G A C
  have hu:0<units q r:=by unfold units;split <;> positivity
  let C₀:=units q r*(16*a*r^2*s)
  have hC₀:0<C₀:=by dsimp [C₀];positivity
  have hC:0<C:=by dsimp [C]; positivity
  let B:=8*((N:ℝ)+j+1)
  have hB:0<B:=by dsimp [B]; positivity
  have hGood:=physical_axis_good hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1 hSmall S hS x q
  have hg (t:Ends→ι):Good (A t):=hGood _ _
  apply jet_operator hC hB hΛ A hg j N e (by dsimp [B];linarith)
  intro p hp w
  let n:=p+j
  have h:=actual_axis_solution_canonical_banks hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1 hSmall S hS x w q n
  have h₀:allSplits (matrixTensor (jetMatrix ρ w (jacMat G q x) n)) (C₀*((n+1).factorial:ℝ)*8^n):=h.1
  have hB':allSplits (fun a=>bank ρ A n a w) (C₀*((n+1).factorial:ℝ)*8^n):=by
    exact (congrArg (fun f=>allSplits f (C₀*((n+1).factorial:ℝ)*8^n)) (bank_matrix ρ (jacMat G q x) n w)).mpr (allSplits_rename _ h₀)
  have hf:((p+j+1).factorial:ℝ)≤((j+1).factorial:ℝ)*((N:ℝ)+j+1)^p:=by exact_mod_cast centred_factorial j p N hp
  have hcap:C₀*((n+1).factorial:ℝ)*8^n≤C*B^p:=by
    calc
      _ ≤ C₀*(((j+1).factorial:ℝ)*((N:ℝ)+j+1)^p)*8^n:=by gcongr
      _ = C*B^p:=by dsimp [C₀,C,n,B];rw [pow_add,mul_pow];ring
  intro P hP hnP a b
  exact (hB' P hP hnP a b).trans (by gcongr)
end
end ColdStartV13.VisitGaussianPhysicalAxisJets
#print axioms ColdStartV13.VisitGaussianPhysicalAxisJets.physical_axis_jet
