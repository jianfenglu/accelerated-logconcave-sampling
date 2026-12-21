import ColdStartV13.VisitGaussianOperatorAlgebra
import ColdStartV13.ClockActualAxisReadout
namespace ColdStartV13.VisitGaussianPhysicalMultiplier
open Set Finset MeasureTheory
open ColdStartV13.GaussianSobolev ColdStartV13.GaussianSobolevGrowth ColdStartV13.ClockMatrixInverse
open ColdStartV13.ClockMatrixEndpoint ColdStartV13.ClockAllSlotMatrixProduct ColdStartV13.ImplicitRowTensorSlots
open ColdStartV13.CumulantMajorant ColdStartV13.ImplicitRowContractions ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open ColdStartV13.VisitGaussianCutAction ColdStartV13.VisitGaussianMultiplier ColdStartV13.VisitGaussianAdmissible ColdStartV13.VisitGaussianOperator
open ColdStartV13.ClockActualAxisWeightedEndpoints (units)
open ColdStartV13.ClockActualAxisWeightedWitness ColdStartV13.ClockAxisEndpoint
open private ColdStartV13.ImplicitRowTensorSlots.splitBound_instanceEq from ColdStartV13.ImplicitRowTensorSlots
open scoped ContDiff
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E"=>V ι

private def leftMask (D:Type): Slots D→Prop:= Sum.elim (fun _=>True) (fun _=>False)
private def leftLabels {D:Type}:((D→ι)×ι)≃(Subtype (leftMask D)→ι) where
  toFun p t := match t with
    | ⟨.inl (.inl d),_⟩=>p.1 d
    | ⟨.inl (.inr _),_⟩=>p.2
    | ⟨.inr _,h⟩=>False.elim h
  invFun f:=(fun d=>f ⟨.inl (.inl d),trivial⟩,f ⟨.inl (.inr PUnit.unit),trivial⟩)
  left_inv _:=rfl
  right_inv f:=by
    funext t
    rcases t with ⟨(⟨d|⟨⟩⟩|⟨⟩),h⟩ <;> first | rfl | exact False.elim h
private def rightLabels {D:Type}:ι≃({t//¬leftMask D t}→ι) where
  toFun i _:=i
  invFun f:=f ⟨.inr PUnit.unit,id⟩
  left_inv _:=rfl
  right_inv f:=by
    funext t
    rcases t with ⟨(d|⟨⟩),h⟩
    · exact False.elim (h trivial)
    · rfl

/-- The canonical matrix endpoint split keeps every Gaussian derivative label on the output. -/
theorem endpoint_kernel (ρ:ℝ) (A:ι→ι→E→ℝ) (n:ℕ) (w:E) {C:ℝ} (hC:0≤C)
    (h:allSplits (matrixTensor (jetMatrix ρ w A n)) C):
    KernelBound ρ (fun i j=>A j i) n w C:=by
  classical
  let T:=matrixTensor (jetMatrix ρ w A n)
  let P:=leftMask (Fin n)
  have hh:splitBound (flatten T P) C :=
    (ColdStartV13.ImplicitRowTensorSlots.splitBound_instanceEq (Fintype.ofFinite _) inferInstance (Fintype.ofFinite _) inferInstance _ _).mp
      (h P ⟨.inl (.inr PUnit.unit),trivial⟩ ⟨.inr PUnit.unit,id⟩)
  have H:=splitBound_reindex hh (leftLabels (D:=Fin n)) (rightLabels (D:=Fin n))
  have HE:splitBound (inputRows (jetMatrix ρ w A n)) C:=by
    convert H using 1
    funext p i
    unfold inputRows flatten T matrixTensor
    congr 1 <;> simp [P,leftMask,leftLabels,rightLabels] <;> rfl
  intro m
  have HH:=energyBound_of_splitBound hC HE m
  simpa only [energy,Fintype.sum_prod_type,action,inputRows,jetMatrix,ColdStartV13.ClockProductRows.jet] using HH

private theorem factorial_cap (N n:ℕ) (hn:n≤N):(n+1).factorial≤(N+1)^n:=by
  induction n with
  | zero=>simp
  | succ n ih=>
    rw [Nat.factorial_succ,pow_succ']
    exact Nat.mul_le_mul (by omega) (ih (by omega))

/-- All random Gaussian Sobolev tests of the actual horizontal residual Jacobian;
q=none is the centre sensitivity and q=some () is the source Jacobian minus identity. -/
theorem physical_axis {U:E→ℝ} {κ a r s:ℝ}
    (hk:1≤κ) (ha:0<a) (hr:0<r) (hr1:r≤1) (hU:ContDiff ℝ 1 U)
    (hsc:StrongConvexOn univ κ⁻¹ U) (hLip:∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀:E) (hmode:∀ x,U x₀≤U x) (hs:0<s) (hs1:s<1) (hSmall:a*(r*s)^2≤1/8)
    (S:(E×E)→ℝ→E) (hS:∀ p,S p 0=p.2 ∧ ∀ t∈Icc 0 s, HasDerivWithinAt (S p)
      (-r • meanForce (gibbs (scaledPotential U a)) (scaledPotential U a)
        (r*Real.sqrt (1-t^2)) (p.1+(r*t) • S p t)) (Icc 0 s) t)
    (x:E) (q:Option Unit) (N:ℕ) {Λ:ℝ} (hΛ:0<Λ) (hN:16*(N:ℝ)*(N+1)≤Λ):
    let ρ:=Real.sqrt (1-s^2)/2
    let G:=fun x w=>S (x,w) s-w
    let A:=fun i j=>jacMat G q x j i
    let C:=units q r*(16*a*r^2*s)
    Operator ρ Λ N 0 (2*C) A:=by
  intro ρ G A C
  have hunit:0<units q r:=by unfold units;split <;> positivity
  have hC:0<C:=by dsimp [C]; positivity
  let D:=8*((N:ℝ)+1)
  have hD:0<D:=by dsimp [D]; positivity
  have hAc:∀ i j,ContDiff ℝ ∞ (A i j):=by
    obtain ⟨_,_,hP,_⟩:=ColdStartV13.GainAxisPhysicalWeightedWitness.actual_axis_solution_weighted_tests hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1 hSmall S hS (some ():Option Unit)
    exact fun i j=>(jacMat_smooth G (some ()) q x hP j i).of_le (by simp)
  have hK (p:ℕ) (hp:p≤N) (w:E):KernelBound ρ A p w (C*D^p):=by
    have h:=actual_axis_solution_canonical_banks hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1 hSmall S hS x w q p
    have hc:0≤C*((p+1).factorial:ℝ)*8^p:=by positivity
    have HH:=endpoint_kernel ρ (jacMat G q x) p w hc h.1
    have hf:((p+1).factorial:ℝ)≤((N:ℝ)+1)^p:=by exact_mod_cast factorial_cap N p hp
    have hc':C*((p+1).factorial:ℝ)*8^p≤C*D^p:=by
      dsimp [D];rw [mul_pow];nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf hC.le) (pow_nonneg (by norm_num:0≤(8:ℝ)) p)]
    intro m
    exact (HH m).trans (mul_le_mul_of_nonneg_right ((sq_le_sq₀ hc (hc.trans hc')).2 hc') (sum_nonneg (fun _ _=>sq_nonneg _)))
  intro V hV M hM hB n hn
  have H:=base_multiplier hC hD hΛ hM A V hAc (fun i=>(hV i).smooth) N (by dsimp [D];linarith) hK
    (fun _ _ v i=>((hV i).scaleDer ρ (List.ofFn v)).memSq) hB n hn
  exact H.2.trans_eq (by ring)
end
end ColdStartV13.VisitGaussianPhysicalMultiplier
#print axioms ColdStartV13.VisitGaussianPhysicalMultiplier.endpoint_kernel
#print axioms ColdStartV13.VisitGaussianPhysicalMultiplier.physical_axis
