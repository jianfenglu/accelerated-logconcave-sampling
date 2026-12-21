import ColdStartV13.VisitImpulseLocalSignedClockQuadrature

/-! Taking the true conditional signed expectation of the positive
quadrature. The absolute value is applied only after the signed
full-tape identity, reproducing the opening cost and signed prefixes. -/
namespace ColdStartV13.VisitImpulseFibreQuadratureCombine
open Finset Set MeasureTheory
open ColdStartV13.Quadrature ColdStartV13.VisitGrid ColdStartV13.VisitController
open scoped ENNReal
noncomputable section
variable {Y:Type*} [MeasurableSpace Y]

theorem actual (ρ:Measure Y) (p:ℕ) (hp:1≤p)
    (Z O:Y→ℝ) (hO:Integrable O ρ) (F:Clock p→Y→ℝ)
    (hF:∀j,Integrable (F j) ρ)
    (hZ:∀y,Z y=∑j:Clock p,clenshawCurtis (gridN p) j*(O y+F j y)):
    ENNReal.ofReal |∫y,Z y ∂ρ|≤
      (∫⁻y,ENNReal.ofReal |O y| ∂ρ)+
      ∑j:Clock p,ENNReal.ofReal (clenshawCurtis (gridN p) j)*ENNReal.ofReal |∫y,F j y ∂ρ|:=by
  let w:=fun j:Clock p=>clenshawCurtis (gridN p) j
  let D:=fun j:Clock p=>∫y,F j y ∂ρ
  let A:=∫y,O y ∂ρ
  have hw(j:Clock p):0≤w j:=(clenshawCurtis_bounds (gridN p) j).1.le
  have hmass:(∑j:Clock p,w j)=1:=by
    rw [Fin.sum_univ_eq_sum_range (fun j:ℕ=>clenshawCurtis (gridN p) j)]
    simpa only [clenshawCurtis,order_gridN p hp] using weight_mass_one (gridN p) _
  have hI:(∫y,Z y ∂ρ)=A+∑j:Clock p,w j*D j:=by
    let N:Clock p→Y→ℝ:=fun j y=>w j*(O y+F j y)
    have hN(j:Clock p):Integrable (N j) ρ:=(hO.add (hF j)).const_mul (w j)
    simp_rw [hZ]
    change (∫y,∑ j:Clock p,N j y ∂ρ)=_
    rw [integral_finsetSum Finset.univ (fun j _=>hN j)]
    have hf(j:Clock p):(∫y,N j y ∂ρ)=w j*(A+D j):=by
      change (∫y,w j*(O y+F j y) ∂ρ)=_
      rw [integral_const_mul,integral_add hO (hF j)]
    simp_rw [hf,mul_add,sum_add_distrib,←sum_mul,hmass,one_mul]
  have hB:|∫y,Z y ∂ρ|≤|A|+∑j:Clock p,w j*|D j|:=by
    rw [hI]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    apply Finset.sum_le_sum
    intro j _
    rw [abs_mul,abs_of_nonneg (hw j)]
  refine (ENNReal.ofReal_le_ofReal hB).trans ?_
  rw [ENNReal.ofReal_add (abs_nonneg _) (sum_nonneg (fun j _=>mul_nonneg (hw j) (abs_nonneg _))),
    ENNReal.ofReal_sum_of_nonneg (fun j _=>mul_nonneg (hw j) (abs_nonneg _))]
  simp_rw [ENNReal.ofReal_mul (hw _)]
  refine add_le_add ?_ le_rfl
  calc
    _≤ENNReal.ofReal (∫y,|O y| ∂ρ):=ENNReal.ofReal_le_ofReal abs_integral_le_integral_abs
    _=_:=ofReal_integral_eq_lintegral_ofReal hO.abs (ae_of_all _ (fun _=>abs_nonneg _))

end
end ColdStartV13.VisitImpulseFibreQuadratureCombine
#print axioms ColdStartV13.VisitImpulseFibreQuadratureCombine.actual
