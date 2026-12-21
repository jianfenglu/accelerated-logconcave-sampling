import ColdStartV13.LocalResidualNodes
import ColdStartV13.VisitArithmetic
import ColdStartV13.QuadratureExact

/-! Clenshaw–Curtis exactly integrates the parsed local-clock G residual
velocity. Primitive time coefficients have degree N0+1, while its
instantaneous rate coefficients have degree N0. -/
open private ColdStartV13.VisitCoefficients.prim ColdStartV13.VisitCoefficients.ones ColdStartV13.VisitCoefficients.psize from ColdStartV13.VisitCoefficients
namespace ColdStartV13.LocalGQuadrature
open Polynomial Finset MeasureTheory
open ColdStartV13.VisitGrid ColdStartV13.VisitController ColdStartV13.VisitCoefficients
open ColdStartV13.VisitArithmetic ColdStartV13.QuadratureTail ColdStartV13.Quadrature
open ColdStartV13.QuadratureExact ColdStartV13.LocalResidualNodes
open scoped Polynomial

noncomputable section

def antiPoly (P : ℝ[X]) (n : ℕ) : ℝ[X] :=
  ∑ j ∈ range (n+1), C (P.coeff j/(j+1:ℕ))*X^(j+1)

theorem antiPoly_degree (P : ℝ[X]) (n : ℕ) : (antiPoly P n).natDegree≤n+1 := by
  unfold antiPoly
  exact natDegree_sum_le_of_forall_le _ _ fun j hj =>
    (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le _).trans (by have := mem_range.mp hj; omega))

theorem antiPoly_eval (P : ℝ[X]) (n : ℕ) (u : ℝ) :
    (antiPoly P n).eval u=integPolynomial P (n+1) u := by
  unfold antiPoly integPolynomial
  simp only [eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]
  refine sum_congr rfl fun j _ => ?_
  rw [div_mul_eq_mul_div]

def factor (n j i : ℕ) : ℝ :=
  (2*endpointFactor n j/(n:ℝ))*(endpointFactor n i*Real.cos ((j:ℝ)*angle n i))

def ratePoly (n : ℕ) (i : Index n) : ℝ[X] :=
  ∑ j ∈ range (n+1), C (factor n j i)*shiftedModePoly j

def primitivePoly (n : ℕ) (i : Index n) : ℝ[X] :=
  ∑ j ∈ range (n+1), C (factor n j i)*antiPoly (shiftedModePoly j) j

theorem ratePoly_degree (n : ℕ) (i : Index n) :
    (ratePoly n i).natDegree≤n+1 := by
  unfold ratePoly
  exact natDegree_sum_le_of_forall_le _ _ fun j hj =>
    (natDegree_C_mul_le _ _).trans ((shiftedMode_degree _).trans (Nat.le_of_lt (mem_range.mp hj)))

theorem primitivePoly_degree (n : ℕ) (i : Index n) :
    (primitivePoly n i).natDegree≤n+1 := by
  unfold primitivePoly
  exact natDegree_sum_le_of_forall_le _ _ fun j hj =>
    (natDegree_C_mul_le _ _).trans ((antiPoly_degree _ _).trans (by have := mem_range.mp hj; omega))

theorem ratePoly_eval (n : ℕ) (i : Index n) (u : ℝ) : (ratePoly n i).eval u=value n u i := by
  unfold ratePoly value readRow datumWeight factor
  simp only [eval_finsetSum,eval_mul,eval_C,shiftedMode_eval]
  exact sum_congr rfl fun j _ => mul_comm _ _

theorem primitivePoly_eval (n : ℕ) (i : Index n) (u : ℝ) :
    (primitivePoly n i).eval u=ColdStartV13.VisitCoefficients.prim n u i := by
  unfold primitivePoly ColdStartV13.VisitCoefficients.prim integ readRow datumWeight factor
  simp only [eval_finsetSum,eval_mul,eval_C,antiPoly_eval]
  exact sum_congr rfl fun j _ => by
    rw [show ColdStartV13.VisitCoefficients.ones = fun _ => 1 from rfl,unweighted_moments_coeff]
    exact mul_comm _ _

def gScalarFactor (p : ℕ) (j : Cube p) : ℝ :=
  (value (2^p) 0 j.2.1-value (2^p) 1 j.2.1)*value (2^p) (1/2) j.2.2

theorem gRow_poly (p : ℕ) (j : Cube p) :
    ∃ P : ℝ[X], P.natDegree≤(2^p)^2+1 ∧ ∀ u,P.eval u=gRow p u j := by
  refine ⟨C (gScalarFactor p j)*primitivePoly ((2^p)^2) j.1,
    (natDegree_C_mul_le _ _).trans (primitivePoly_degree _ _),?_⟩
  intro u
  rw [eval_mul,eval_C,primitivePoly_eval]
  simp only [gScalarFactor,gRow,tensor,Pi.sub_apply,ColdStartV13.VisitCoefficients.psize]
  ring

theorem gRate_poly (p : ℕ) (j : Cube p) :
    ∃ P : ℝ[X], P.natDegree≤(2^p)^2+1 ∧ ∀ u,P.eval u=gRate p u j := by
  refine ⟨C (gScalarFactor p j)*ratePoly ((2^p)^2) j.1,
    (natDegree_C_mul_le _ _).trans (ratePoly_degree _ _),?_⟩
  intro u
  rw [eval_mul,eval_C,ratePoly_eval]
  unfold gScalarFactor gRate tensor
  ring

/-- Scalar or vector readouts of actual gRow and gRate are integrated by
the output weights, not by a new quadrature rule. -/
theorem g_coeff_exact {p : ℕ} (hp : 1≤p) (j : Cube p) (h : Bool) :
    let g := if h then (fun u => gRow p u j) else (fun u => gRate p u j)
    (∑ i : Clock p, outputWeight p i * g (node ((2^p)^2) i)) = ∫ u in (0:ℝ)..1,g u := by
  intro g
  have hP : ∃ P : ℝ[X],P.natDegree≤(2^p)^2+1 ∧ ∀ u,P.eval u=g u := by
    cases h
    · exact gRate_poly p j
    · exact gRow_poly p j
  obtain ⟨P,hD,he⟩ := hP
  have hD' : P.natDegree≤order (gridN p)+1 := by rw [order_gridN p hp]; exact hD
  have hh := clenshawCurtis_exact (n:=gridN p) P hD'
  rw [order_gridN p hp] at hh
  simp_rw [he] at hh
  rw [←hh]
  exact Fin.sum_univ_eq_sum_range (fun i => clenshawCurtis (gridN p) i*g (node ((2^p)^2) i)) _


section Readout
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {p : ℕ} {q L r : ℝ}

theorem outputWeight_mass (hp : 1≤p) : (∑ i : Clock p, outputWeight p i) = 1 := by
  have hD : (1:ℝ[X]).natDegree ≤ order (gridN p)+1 := by simp
  have h := clenshawCurtis_exact (n:=gridN p) 1 hD
  simp only [eval_one,mul_one,intervalIntegral.integral_const,sub_zero,one_smul] at h
  rw [order_gridN p hp] at h
  exact (Fin.sum_univ_eq_sum_range (fun i => clenshawCurtis (gridN p) i) _).trans h

theorem g_coeff_continuous (p : ℕ) (j : Cube p) (h : Bool) :
    Continuous (if h then (fun u => gRow p u j) else (fun u => gRate p u j)) := by
  obtain ⟨P,_,hP⟩ : ∃ P : ℝ[X],P.natDegree≤(2^p)^2+1 ∧ ∀ u,
    P.eval u=(if h then (fun t => gRow p t j) else (fun t => gRate p t j)) u := by
    cases h
    · exact gRate_poly p j
    · exact gRow_poly p j
  exact (funext hP) ▸ P.continuous

theorem g_readout_exact (hp : 1≤p) (h : Bool) (Q : Cube p→E) :
    let g := fun u j => (if h then (fun t => gRow p t j) else (fun t => gRate p t j)) u
    (∑ i : Clock p, outputWeight p i • (∑ j : Cube p, g (node ((2^p)^2) i) j • Q j)) =
      ∫ u in (0:ℝ)..1, ∑ j : Cube p, g u j • Q j := by
  intro g
  have hC (j : Cube p) : Continuous (fun u => g u j) := g_coeff_continuous p j h
  have hi : ∀ j ∈ univ, IntervalIntegrable (fun u => g u j • Q j) volume 0 1 :=
    fun j _ => ((hC j).smul continuous_const).intervalIntegrable 0 1
  rw [intervalIntegral.integral_finsetSum hi]
  simp only [smul_sum,smul_smul,intervalIntegral.integral_smul_const]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_smul]
  exact congrArg (fun a : ℝ => a • Q j) (g_coeff_exact hp j h)

def physicalDeltaG (F : ColdStartV13.ComparisonTableTree.Frame p q L E) (hr : 0<r) (hr1 : r≤1)
    (u : ℝ) (z : E×(E×E)) (w : E×E) : E :=
  deriv (fun t => fittedG F hr hr1 t z) u -
    fderiv ℝ (fun a : E×E => fittedG F hr hr1 u (z.1,a)) z.2 w

open ColdStartV13.LocalZeroGainBlock ColdStartV13.ComparisonTableTree in
theorem physicalDeltaG_eq (F : Frame p q L E) (hr : 0<r) (hr1 : r≤1)
    (u : ℝ) (z : E×(E×E)) (w : E×E)
    (hF : ∀ j : Cube p,DifferentiableAt ℝ (fun a : E×E => actualForce F hr hr1 (z.1,a) j) z.2) :
    physicalDeltaG F hr hr1 u z w =
       (1/2:ℝ) • (∑ j : Cube p, gRate p u j • actualForce F hr hr1 z j) -
       (w.2+(1/2:ℝ) • ∑ j : Cube p, gRow p u j •
          fderiv ℝ (fun a : E×E => actualForce F hr hr1 (z.1,a) j) z.2 w) := by
  have hG : (fun a : E×E => fittedG F hr hr1 u (z.1,a)) =
      (fun a : E×E => a.2+(1/2:ℝ) • ∑ j, gRow p u j • actualForce F hr hr1 (z.1,a) j) := by
    funext a
    rw [fittedG,phi0_eq]
    simp only [zeroRowG,Pi.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum]
  have hD := ((ContinuousLinearMap.snd ℝ E E).hasFDerivAt (x:=z.2)).add
    ((HasFDerivAt.fun_sum (u:=Finset.univ) (fun j _ => (hF j).hasFDerivAt.const_smul (gRow p u j))).const_smul (1/2:ℝ))
  have he := congrArg (fun A : (E×E)→L[ℝ]E => A w) hD.fderiv
  unfold physicalDeltaG
  rw [(fittedG_hasDerivAt F hr hr1 u z).deriv,hG]
  congr 1
  simp only [add_apply,_root_.sum_apply,smul_apply] at he
  exact he

open ColdStartV13.LocalZeroGainBlock ColdStartV13.ComparisonTableTree in
/-- At the actual quadrature nodes the local residual vanishes exactly.
The time-integrated momentum defect is therefore the weighted nodal
sum of the complete defect plus force residual from the source table. -/
theorem physical_quadrature_transfer (hp : 1≤p) (F : Frame p q L E) (hr : 0<r) (hr1 : r≤1)
    (z : E×(E×E)) (w : E×E)
    (hF : ∀ j : Cube p,DifferentiableAt ℝ (fun a : E×E => actualForce F hr hr1 (z.1,a) j) z.2) :
    (∑ i : Clock p, outputWeight p i • (physicalDeltaG F hr hr1 (node ((2^p)^2) i) z w +
      localResidual F hr hr1 (node ((2^p)^2) i) z)) =
      ∫ u in (0:ℝ)..1, physicalDeltaG F hr hr1 u z w := by
  let A := fun u => ∑ j : Cube p, gRate p u j • actualForce F hr hr1 z j
  let B := fun u => ∑ j : Cube p, gRow p u j •
      fderiv ℝ (fun a : E×E => actualForce F hr hr1 (z.1,a) j) z.2 w
  have ha : Continuous A := continuous_finsetSum _ (fun j _ =>
    (g_coeff_continuous p j false).smul continuous_const)
  have hb : Continuous B := continuous_finsetSum _ (fun j _ =>
    (g_coeff_continuous p j true).smul continuous_const)
  simp_rw [actual_residual_at_quadrature hp,add_zero,physicalDeltaG_eq F hr hr1 _ z w hF]
  change (∑ i : Clock p, outputWeight p i •
    ((1/2:ℝ) • A (node ((2^p)^2) i) -
      (w.2+(1/2:ℝ) • B (node ((2^p)^2) i)))) =
      ∫ u in (0:ℝ)..1, (1/2:ℝ) • A u - (w.2+(1/2:ℝ) • B u)
  have haI : IntervalIntegrable (fun t => (1/2:ℝ) • A t) volume 0 1 :=
    ((continuous_const (y:=(1/2:ℝ))).smul ha).intervalIntegrable _ _
  have hbI : IntervalIntegrable (fun t => (1/2:ℝ) • B t) volume 0 1 :=
    ((continuous_const (y:=(1/2:ℝ))).smul hb).intervalIntegrable _ _
  have hwI : IntervalIntegrable (fun _ : ℝ => w.2) volume 0 1 := intervalIntegrable_const
  rw [intervalIntegral.integral_sub haI (hwI.add hbI),intervalIntegral.integral_add hwI hbI]
  simp only [smul_sub,smul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    intervalIntegral.integral_smul,intervalIntegral.integral_const,sub_zero,one_smul]

  have hf (a : ℝ→E) :
      (∑ i : Clock p, outputWeight p i • ((1/2:ℝ) • a (node ((2^p)^2) i))) =
        (1/2:ℝ) • ∑ i : Clock p, outputWeight p i • a (node ((2^p)^2) i) := by
    simp_rw [smul_comm (outputWeight p _) (1/2:ℝ)]
    rw [Finset.smul_sum]
  have hconst : (∑ i : Clock p, outputWeight p i • w.2)=w.2 := by
    rw [← Finset.sum_smul,outputWeight_mass hp,one_smul]
  have hA : (∑ i : Clock p, outputWeight p i • A (node ((2^p)^2) i)) = ∫ t in (0:ℝ)..1, A t :=
    g_readout_exact hp false _
  have hB : (∑ i : Clock p, outputWeight p i • B (node ((2^p)^2) i)) = ∫ t in (0:ℝ)..1, B t :=
    g_readout_exact hp true _
  rw [hf A,hf B,hconst,hA,hB]

end Readout

end
end ColdStartV13.LocalGQuadrature
