import ColdStartV13.VisitImpulseLocalGPolynomial

/-! The exact positive original local quadrature weights pass a
nonnegative cumulative cost through to the original unit clock.
No modified sampling endpoints and no dimension-dependent multiplier. -/
namespace ColdStartV13.VisitImpulseLocalClockTimePrice
open Set MeasureTheory Finset
open ColdStartV13.Quadrature ColdStartV13.QuadratureError ColdStartV13.VisitGrid ColdStartV13.VisitController
open scoped ENNReal
noncomputable section

theorem weights (p:ℕ) (hp:1≤p) :
    (∑ j:Clock p,ENNReal.ofReal (clenshawCurtis (gridN p) j))=1 := by
  have hnn (j : Clock p) : 0 ≤ clenshawCurtis (gridN p) j :=
    (clenshawCurtis_bounds (gridN p) j).1.le
  have hcast :
      ENNReal.ofReal (∑ j : Clock p, clenshawCurtis (gridN p) j) =
        ∑ j : Clock p, ENNReal.ofReal (clenshawCurtis (gridN p) j) :=
    ENNReal.ofReal_sum_of_nonneg (fun j _ => hnn j)
  rw [← hcast]
  have h:(∑ j:Clock p,clenshawCurtis (gridN p) j)=1:=by
    rw [Fin.sum_univ_eq_sum_range (fun j:ℕ=>clenshawCurtis (gridN p) j)]
    simpa only [clenshawCurtis,order_gridN p hp] using weight_mass_one (gridN p) _
  rw [h,ENNReal.ofReal_one]

theorem cumulative (p:ℕ) (hp:1≤p) (F:ℝ→ℝ≥0∞) :
    (∑ j:Clock p,ENNReal.ofReal (clenshawCurtis (gridN p) j)*
      (∫⁻t in Ioc (0:ℝ) (node ((2^p)^2) j),F t))
      ≤∫⁻t in Ioc (0:ℝ) 1,F t := by
  calc
    _≤∑j:Clock p,ENNReal.ofReal (clenshawCurtis (gridN p) j)*
        (∫⁻t in Ioc (0:ℝ) 1,F t):=by
      apply Finset.sum_le_sum
      intro j _
      apply mul_le_mul_right
      exact lintegral_mono_set (Ioc_subset_Ioc_right (node_mem_unitInterval ((2^p)^2) j).2)
    _=_:=by rw [←Finset.sum_mul,weights p hp,one_mul]

end
end ColdStartV13.VisitImpulseLocalClockTimePrice
#print axioms ColdStartV13.VisitImpulseLocalClockTimePrice.weights
#print axioms ColdStartV13.VisitImpulseLocalClockTimePrice.cumulative
